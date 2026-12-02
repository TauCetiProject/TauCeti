/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Adjoint
public import Mathlib.Topology.Algebra.Module.Complement
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Compatibility conditions for Fredholm operators

For a continuous linear map `T : E → F` between Hilbert spaces with closed range, the equation
`T x = y` is solvable exactly when `y` is orthogonal to the kernel of the adjoint `T†`. If
`z₁, …, z_m` is a basis of `ker T†`, the solvability conditions are the `m` equations
`⟪zᵢ, y⟫ = 0`: these compatibility functionals are continuous and linearly independent (by
`LinearIndependent.innerSL` of the module `TauCeti.Analysis.InnerProductSpace.Dual`, applied to
the basis), and their number `m` is the dimension of `ker T†`, which is isomorphic to the
cokernel of `T`. That no family of fewer than `dim coker T` linear functionals, continuous or not,
has the range of `T` as its common kernel is the general codimension count of the module
`TauCeti.LinearAlgebra.Dual.Codimension`.

For a Fredholm operator of index zero this gives the **Fredholm alternative** in its quantitative
form: either `T` is bijective, or `T` has a nonzero kernel and `T x = y` is solvable exactly when
`y` satisfies `dim ker T` independent compatibility conditions `⟪zᵢ, y⟫ = 0`, with `zᵢ` running
over a basis of `ker T†`.

Outside Hilbert spaces the compatibility conditions come from a pairing: for a closed subspace `R`
of a topological vector space `Y`, a semilinear pairing `B : Z → (Y →L 𝕜)`, a linear map
`D : Z →ₗ Y` with dense range and a finite-dimensional `K ⊆ Z` on which `B v (D v) = 0` only for
`v = 0`, if the elements `D z` satisfying the conditions `B v (D z) = 0`, `v ∈ K`, lie in `R`, then
so does every `y ∈ Y` satisfying them. The proof projects `Y` onto the common kernel of the
conditions along `D K`, and uses density. When `R` is exactly the common kernel it has codimension
`dim K`. This is how the cokernel of an elliptic operator on a compact manifold is identified with
the kernel of its formal adjoint, with `D` the inclusion of smooth sections.

## Main results

* `ContinuousLinearMap.mem_range_iff_forall_mem_ker_adjoint_inner_eq_zero`: for closed range,
  `y ∈ range T` exactly when `⟪z, y⟫ = 0` for every `z ∈ ker T†`.
* `ContinuousLinearMap.mem_range_iff_forall_inner_basis_eq_zero` and
  `ContinuousLinearMap.iInf_ker_innerSL_basis_eq_range`: it suffices to test `z` against a basis
  of `ker T†`.
* `ContinuousLinearMap.IsFredholm.bijective_or_exists_basis_of_index_eq_zero`: the Fredholm
  alternative for operators of index zero, with `dim ker T` compatibility conditions.
* `TauCeti.mem_of_forall_apply_eq_zero_of_denseRange`: compatibility conditions given by a
  pairing, checked on a dense subspace.
* `TauCeti.finrank_quotient_eq_finrank_of_forall_mem_iff`: a subspace cut out by the pairings with
  `K` has codimension `dim K`.
* `TauCeti.isTopCompl_map_iInf_ker`: the image `D K` and the common kernel of the pairings with `K`
  are topological complements.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 2.19 (closed ranges are orthogonal to adjoint kernels) and Theorem 6.6 (the Fredholm
  alternative).
-/

public section

open Module
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Compatibility conditions.** For a continuous linear map with closed range, `T x = y` is
solvable exactly when `y` is orthogonal to the kernel of the adjoint. -/
theorem mem_range_iff_forall_mem_ker_adjoint_inner_eq_zero (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) {y : F} :
    y ∈ LinearMap.range (T : E →ₗ[𝕜] F) ↔
      ∀ z ∈ LinearMap.ker (T† : F →ₗ[𝕜] E), ⟪z, y⟫_𝕜 = 0 := by
  rw [T.range_eq_orthogonal_ker_adjoint_of_isClosed_range hT, Submodule.mem_orthogonal]

/-- For a continuous linear map with closed range, `T x = y` is solvable exactly when `y` is
orthogonal to every vector of a basis of the kernel of the adjoint. -/
theorem mem_range_iff_forall_inner_basis_eq_zero (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    (b : Basis ι 𝕜 (LinearMap.ker (T† : F →ₗ[𝕜] E))) {y : F} :
    y ∈ LinearMap.range (T : E →ₗ[𝕜] F) ↔ ∀ i, ⟪(b i : F), y⟫_𝕜 = 0 := by
  rw [T.mem_range_iff_forall_mem_ker_adjoint_inner_eq_zero hT]
  refine ⟨fun h i ↦ h _ (b i).property, fun h z hz ↦ ?_⟩
  -- The linear functional `z ↦ ⟪y, z⟫` on `ker T†` vanishes on the basis `b`, hence everywhere.
  have hf : (innerSL 𝕜 y : F →ₗ[𝕜] 𝕜).comp (LinearMap.ker (T† : F →ₗ[𝕜] E)).subtype = 0 :=
    b.ext fun i ↦ by simpa [inner_eq_zero_symm] using h i
  simpa [inner_eq_zero_symm] using LinearMap.congr_fun hf ⟨z, hz⟩

/-- For a continuous linear map with closed range, the range is the common kernel of the
continuous compatibility functionals `⟪zᵢ, ·⟫`, for `zᵢ` running over a basis of the kernel of
the adjoint. -/
theorem iInf_ker_innerSL_basis_eq_range (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    (b : Basis ι 𝕜 (LinearMap.ker (T† : F →ₗ[𝕜] E))) :
    ⨅ i, LinearMap.ker (innerSL 𝕜 (b i : F) : F →ₗ[𝕜] 𝕜) = LinearMap.range (T : E →ₗ[𝕜] F) := by
  ext y
  simp [T.mem_range_iff_forall_inner_basis_eq_zero hT b]

/-- **The Fredholm alternative** for a Fredholm operator `T` of index zero between Hilbert
spaces: either `T` is bijective, or `T` has a nonzero kernel and the kernel of the adjoint has a
basis `zᵢ` indexed by `Fin (dim ker T)` such that `T x = y` is solvable exactly when
`⟪zᵢ, y⟫ = 0` for every `i`. The compatibility functionals `⟪zᵢ, ·⟫` are linearly independent
by `LinearIndependent.innerSL` of the module `TauCeti.Analysis.InnerProductSpace.Dual`. -/
theorem IsFredholm.bijective_or_exists_basis_of_index_eq_zero {T : E →L[𝕜] F}
    (hT : T.IsFredholm) (h0 : T.index = 0) :
    Function.Bijective T ∨
      (LinearMap.ker (T : E →ₗ[𝕜] F) ≠ ⊥ ∧
        ∃ b : Basis (Fin (finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)))) 𝕜
            (LinearMap.ker (T† : F →ₗ[𝕜] E)),
          ∀ y, y ∈ LinearMap.range (T : E →ₗ[𝕜] F) ↔ ∀ i, ⟪(b i : F), y⟫_𝕜 = 0) := by
  have := hT.finite_coker
  by_cases hker : LinearMap.ker (T : E →ₗ[𝕜] F) = ⊥
  · exact Or.inl (T.bijective_of_injective_of_index_eq_zero (LinearMap.ker_eq_bot.mp hker) h0)
  refine Or.inr ⟨hker, ?_⟩
  -- Index zero and `coker T ≃ ker T†` give `dim ker T† = dim ker T`.
  have e := (T.cokerEquivKerAdjoint hT.isClosed_range).toLinearEquiv
  have := e.finiteDimensional
  have hdim : finrank 𝕜 (LinearMap.ker (T† : F →ₗ[𝕜] E)) =
      finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) := by
    have := T.index_eq_finrank_sub
    rw [← e.finrank_eq]
    omega
  let b := (finBasis 𝕜 (LinearMap.ker (T† : F →ₗ[𝕜] E))).reindex (finCongr hdim)
  exact ⟨b, fun y ↦ T.mem_range_iff_forall_inner_basis_eq_zero hT.isClosed_range b⟩

end ContinuousLinearMap

/-! ### Compatibility conditions given by a pairing -/

namespace TauCeti

section Pairing

variable {𝕜 Y Z d : Type*} [NontriviallyNormedField 𝕜] {σ₁ : 𝕜 →+* 𝕜}
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [AddCommGroup Z] [Module 𝕜 Z]
  {D : Z →ₗ[𝕜] Y} {B : Z →ₛₗ[σ₁] Y →L[𝕜] 𝕜} {K : Submodule 𝕜 Z}

/-- The compatibility functionals `y ↦ (B (b i) y)ᵢ` of a basis `b` of `K` vanish at `y` exactly
when `B v y = 0` for every `v ∈ K`. -/
private theorem pi_basis_apply_eq_zero_iff (b : Basis d 𝕜 K) {y : Y} :
    ContinuousLinearMap.pi (fun i ↦ B (b i)) y = 0 ↔ ∀ v ∈ K, B v y = 0 := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ funext fun i ↦ h _ (b i).property⟩
  -- The semilinear functional `w ↦ B w y` on `K` vanishes on the basis `b`, hence everywhere.
  let f : K →ₛₗ[σ₁] 𝕜 :=
    { toFun w := B w y
      map_add' w w' := by simp
      map_smul' c w := by simp }
  have hf : f = 0 := b.ext fun i ↦ congr_fun h i
  exact LinearMap.congr_fun hf ⟨v, hv⟩

/-- If `B v (D v) = 0` only for `v = 0` in `K`, the compatibility functionals of a finite basis of
`K` restrict to an isomorphism from `K` onto `𝕜ᵈ`. -/
private theorem bijective_pi_basis_comp [Finite d] (b : Basis d 𝕜 K)
    (hB : ∀ v ∈ K, B v (D v) = 0 → v = 0) :
    Function.Bijective
      ((ContinuousLinearMap.pi fun i ↦ B (b i)).toLinearMap ∘ₗ D ∘ₗ K.subtype) := by
  have := Fintype.ofFinite d
  have : FiniteDimensional 𝕜 K := b.finiteDimensional_of_finite
  have hinj : Function.Injective
      ((ContinuousLinearMap.pi fun i ↦ B (b i)).toLinearMap ∘ₗ D ∘ₗ K.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext ?_
    exact hB v v.property ((pi_basis_apply_eq_zero_iff b).1 hv _ v.property)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_eq_card_basis b])).1 hinj⟩

/-- **Compatibility conditions given by a pairing.** Let `R` be a closed subspace of a topological
vector space `Y`, `D : Z →ₗ Y` a linear map with dense range, and `B : Z → (Y →L 𝕜)` a semilinear
pairing. Let `K` be a finite-dimensional subspace of `Z` on which `B v (D v) = 0` only for `v = 0`.
If every `D z` with `B v (D z) = 0` for all `v ∈ K` lies in `R`, then so does every `y ∈ Y` with
`B v y = 0` for all `v ∈ K`. -/
theorem mem_of_forall_apply_eq_zero_of_denseRange [CompleteSpace 𝕜] [IsTopologicalAddGroup Y]
    [ContinuousSMul 𝕜 Y] [FiniteDimensional 𝕜 K] (hD : DenseRange D)
    (hB : ∀ v ∈ K, B v (D v) = 0 → v = 0) {R : Submodule 𝕜 Y} (hR : IsClosed (R : Set Y))
    (hDR : ∀ z, (∀ v ∈ K, B v (D z) = 0) → D z ∈ R) {y : Y} (hy : ∀ v ∈ K, B v y = 0) :
    y ∈ R := by
  set b := Module.finBasis 𝕜 K
  -- The compatibility functionals `Ψ`, and a linear right inverse `σ` of `Ψ` with values in
  -- `D K`, continuous as its domain `𝕜ᵈ` is finite-dimensional.
  set Ψ := ContinuousLinearMap.pi fun i ↦ B (b i)
  set E₀ := LinearEquiv.ofBijective _ (bijective_pi_basis_comp b hB)
  set σ := D ∘ₗ K.subtype ∘ₗ E₀.symm.toLinearMap
  have hΨσ (z) : Ψ (σ z) = z := E₀.apply_symm_apply z
  -- The projection `1 - σ Ψ` maps `Y` into `R`: by density, it suffices to check it on the image
  -- of `D`, which it maps to elements `D z` satisfying the compatibility conditions.
  have hproj (x : Y) : x - σ (Ψ x) ∈ R := by
    refine hD.induction_on x (hR.preimage (continuous_id.sub
      (σ.continuous_of_finiteDimensional.comp Ψ.continuous))) fun z ↦ ?_
    have hz : D z - σ (Ψ (D z)) = D (z - E₀.symm (Ψ (D z))) := by simp [σ]
    rw [hz]
    refine hDR _ ((pi_basis_apply_eq_zero_iff b).1 ?_)
    rw [← hz, map_sub, hΨσ, sub_self]
  have hΨy : Ψ y = 0 := (pi_basis_apply_eq_zero_iff b).2 hy
  simpa [hΨy] using hproj y

/-- **The codimension of a subspace cut out by a pairing.** Let `B : Z → (Y →L 𝕜)` be a semilinear
pairing, `D : Z →ₗ Y` a linear map and `K` a finite-dimensional subspace of `Z` on which
`B v (D v) = 0` only for `v = 0`. A subspace `R` of `Y` consisting of the `y` with `B v y = 0` for
every `v ∈ K` has codimension `dim K`. -/
theorem finrank_quotient_eq_finrank_of_forall_mem_iff [FiniteDimensional 𝕜 K]
    (hB : ∀ v ∈ K, B v (D v) = 0 → v = 0) {R : Submodule 𝕜 Y}
    (hR : ∀ y, y ∈ R ↔ ∀ v ∈ K, B v y = 0) :
    finrank 𝕜 (Y ⧸ R) = finrank 𝕜 K := by
  set b := Module.finBasis 𝕜 K
  set Ψ := ContinuousLinearMap.pi fun i ↦ B (b i)
  -- `R` is the kernel of the compatibility functionals, which are onto `𝕜ᵈ`.
  have hrange : R = LinearMap.ker Ψ.toLinearMap := by
    ext y
    rw [hR, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pi_basis_apply_eq_zero_iff b]
  have hsurj : Function.Surjective Ψ.toLinearMap := fun z ↦
    have ⟨w, hw⟩ := (bijective_pi_basis_comp b hB).2 z
    ⟨_, hw⟩
  rw [hrange, (Ψ.toLinearMap.quotKerEquivOfSurjective hsurj).finrank_eq]
  simp

/-- **A complement cut out by a pairing.** Let `B : Z → (Y →L 𝕜)` be a semilinear pairing,
`D : Z →ₗ Y` a linear map and `K` a finite-dimensional subspace of `Z` on which `B v (D v) = 0` only
for `v = 0`. The image `D K` and the common kernel of the functionals `B v`, `v ∈ K`, are
topological complements in `Y`. -/
theorem isTopCompl_map_iInf_ker [CompleteSpace 𝕜] [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 Y]
    [FiniteDimensional 𝕜 K] (hB : ∀ v ∈ K, B v (D v) = 0 → v = 0) :
    (K.map D).IsTopCompl (⨅ v : K, (B v).ker) := by
  set b := Module.finBasis 𝕜 K
  set Ψ := ContinuousLinearMap.pi fun i ↦ B (b i)
  -- The common kernel is the kernel of the compatibility functionals `Ψ`.
  have hΨ : (⨅ v : K, (B v).ker) = Ψ.ker := by
    ext y
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [pi_basis_apply_eq_zero_iff b]
    exact ⟨fun h v hv ↦ h ⟨v, hv⟩, fun h v ↦ h v v.property⟩
  -- `Ψ` maps `D K` bijectively onto `𝕜ᵈ`.
  have hbij := bijective_pi_basis_comp b hB
  set A := Ψ ∘L (K.map D).subtypeL
  have hA : Function.Bijective A := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨v, hv, hvy⟩ := y.property
      have h0 : (Ψ.toLinearMap ∘ₗ D ∘ₗ K.subtype) ⟨v, hv⟩ = 0 := by
        simpa [A, hvy] using hy
      have hv0 := hbij.1 (h0.trans (map_zero _).symm)
      rw [Subtype.ext_iff, ← hvy, show v = 0 from congrArg Subtype.val hv0, map_zero,
        ZeroMemClass.coe_zero]
    · obtain ⟨v, hv⟩ := hbij.2 z
      exact ⟨⟨D v, v, v.property, rfl⟩, hv⟩
  rw [hΨ, ← Submodule.range_subtype (K.map D)]
  exact ContinuousLinearMap.isTopCompl_range_ker_of_isInvertible_comp (L := (K.map D).subtypeL)
    ((ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
      (LinearEquiv.ofBijective (A : K.map D →ₗ[𝕜] _) hA).finrank_eq).2 hA.1)

end Pairing

end TauCeti
