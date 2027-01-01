/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology

/-!
# The fibre image in the first homology of a torus mapping torus

Let `T² = Fin 2 → AddCircle 1` and let `φ : T² ≃ₜ T²` be a homeomorphism of the two-torus whose
action on `H₁(T²; ℤ) ≅ Fin 2 → ℤ` is the matrix `A : GL(Fin 2, ℤ)`. The Wang sequence identifies
the image of the fibre inclusion `H₁(T²; ℤ) → H₁(M_φ; ℤ)` with the cokernel of `𝟙 - φ_*` on
`H₁(T²; ℤ)` (`TauCeti.MappingTorus.wangCokernelEquiv`). Under the identification
`torusFirstHomologyEquiv : H₁(T²; ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)` this cokernel is the cokernel of
`𝟙 - A` on `Fin 2 → ℤ`. Therefore the fibre image in `H₁(M_φ; ℤ)` is
`(Fin 2 → ℤ) ⧸ range (𝟙 - A)`; this is the first map of the Wang short exact sequence
`0 → coker(1 - A) → H₁(M_φ; ℤ) → ℤ → 0` for torus bundles `M_A`.

## Main results

* `TauCeti.MappingTorus.torusH1Equiv`: the identification `H₁(T²; ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)`.
* `TauCeti.MappingTorus.coker_torus_action_equiv`: the cokernel of `𝟙 - φ_*` on `H₁(T²; ℤ)` is
  isomorphic to `(Fin 2 → ℤ) ⧸ range (𝟙 - A)` when `φ` acts on `H₁(T²)` by `A`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex

namespace TauCeti

namespace MappingTorus

/-- The two-torus `Fin 2 → AddCircle 1`. -/
abbrev TorusTwo : Type := Fin 2 → AddCircle (1 : ℝ)

/-- The first homology `H₁(T²; ℤ)` of the two-torus is `Fin 2 → ℤ`. -/
def torusH1Equiv :
    ((singularChains ℤ).obj (TopCat.of TorusTwo)).homology 1 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  torusFirstHomologyEquiv (fun _ : Fin 2 => (1 : ℝ)) (fun _ => one_ne_zero)

/-- A linear equivalence carrying a submodule `p` onto `q` induces an equivalence of the
quotients. -/
private noncomputable def cokerMapEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (e : M ≃ₗ[ℤ] N) (p : Submodule ℤ M) (q : Submodule ℤ N)
    (hmap : Submodule.map e.toLinearMap p = q) : (M ⧸ p) ≃ₗ[ℤ] (N ⧸ q) := by
  have hle : p ≤ q.comap e.toLinearMap := by
    intro x hx
    rw [Submodule.mem_comap, ← hmap]
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have hle' : q ≤ p.comap e.symm.toLinearMap := by
    intro y hy
    have hy' : y ∈ Submodule.map e.toLinearMap p := by
      rw [hmap]
      exact hy
    rcases hy' with ⟨x, hx, hxy⟩
    rw [Submodule.mem_comap]
    have : e.symm y = x := by
      rw [← hxy]
      exact e.symm_apply_apply x
    change e.symm y ∈ p
    rw [this]
    exact hx
  let qe : (M ⧸ p) →ₗ[ℤ] (N ⧸ q) := p.mapQ q e.toLinearMap hle
  let qe' : (N ⧸ q) →ₗ[ℤ] (M ⧸ p) := q.mapQ p e.symm.toLinearMap hle'
  have hleft : qe'.comp qe = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective p x
    simp [qe, qe', Submodule.mapQ_apply]
  have hright : qe.comp qe' = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective q y
    simp [qe, qe', Submodule.mapQ_apply]
  exact LinearEquiv.ofBijective qe
    ⟨fun x y hxy => by
      have := congrArg qe' hxy
      simpa [← LinearMap.comp_apply, hleft] using this,
     fun y => by
      refine ⟨qe' y, ?_⟩
      simp [← LinearMap.comp_apply, hright]⟩

/-- **The Wang cokernel of a torus mapping torus is `coker(1 - A)`.** If `φ : T² ≃ₜ T²` acts on
`H₁(T²; ℤ)` by `A : GL(Fin 2, ℤ)`, then the cokernel of `𝟙 - φ_*` on `H₁(T²; ℤ)` is linearly
isomorphic to `(Fin 2 → ℤ) ⧸ range (𝟙 - A)`. By the Wang sequence, this cokernel is the image of
the fibre inclusion in `H₁(M_φ; ℤ)` (`MappingTorus.wangCokernelEquiv`); the present theorem
identifies that coker with the matrix cokernel. -/
theorem coker_torus_action_equiv
    (φ : TorusTwo ≃ₜ TorusTwo) (A : GL (Fin 2) ℤ)
    (hA : ∀ c : ((singularChains ℤ).obj (TopCat.of TorusTwo)).homology 1,
      torusH1Equiv
          ((homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom c) =
        A.val.mulVec (torusH1Equiv c)) :
    Nonempty
      ((((singularChains ℤ).obj (TopCat.of TorusTwo)).homology 1 ⧸
          LinearMap.range
            (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom))
        ≃ₗ[ℤ] ((Fin 2 → ℤ) ⧸ LinearMap.range (LinearMap.id - A.val.mulVecLin))) := by
  let p : Submodule ℤ (((singularChains ℤ).obj (TopCat.of TorusTwo)).homology 1) :=
    LinearMap.range (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom)
  let q : Submodule ℤ (Fin 2 → ℤ) :=
    LinearMap.range (LinearMap.id - A.val.mulVecLin)
  have hmap : Submodule.map torusH1Equiv.toLinearMap p = q := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      refine ⟨torusH1Equiv z, ?_⟩
      simp [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hA z]
    · rintro ⟨z, rfl⟩
      let w : ((singularChains ℤ).obj (TopCat.of TorusTwo)).homology 1 := torusH1Equiv.symm z
      refine ⟨w - (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom w, ?_, ?_⟩
      · exact ⟨w, by simp [LinearMap.sub_apply, LinearMap.id_apply]⟩
      · have hw : torusH1Equiv w = z := by simp [w]
        simp [map_sub, hA w, hw]
  exact ⟨cokerMapEquiv torusH1Equiv p q hmap⟩

end MappingTorus

end TauCeti
