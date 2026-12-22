/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep

/-!
# Tate–Shafarevich kernels in the separable-closure model

Mathlib's `ContinuousCohomology.tateShafarevich` is the common kernel of the localization maps
`Hⁿ(G_K, A) → Hⁿ(G_{K_v}, A)` along `Field.absoluteGaloisGroup.map (algebraMap K K_v)`, a map
defined with algebraic closures. The explicit low-degree cohomology of a discrete Galois module
`M` uses `Gal(Kˢ/K)` and the maps `absoluteGaloisGroupMap τ` of embeddings `τ : Kˢ → K_vˢ`. This
file compares the two, so that a class of a Tate–Shafarevich kernel in degree two can be used on
the explicit model.

## Main results

* `TauCeti.exists_ringHom_absoluteGaloisGroup_map`: Mathlib's map `G_L → G_K` is restriction along
  an embedding of algebraic closures.
* `TauCeti.exists_absoluteGaloisGroupMap_eq_map`: read on separable closures, it is
  `absoluteGaloisGroupMap τ` for an embedding `τ : Kˢ →ₐ[K] Lˢ`.
* `TauCeti.explicitMap2_eq_zero_of_mem_tateShafarevich`: a class of the Tate–Shafarevich kernel in
  degree two has zero pullback to `H²(Gal(K_vˢ/K_v), N)`, for every coefficient map `M → N`
  compatible with such a `τ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §8.6.
-/

public section

namespace TauCeti

open CategoryTheory ContCohomology

universe u v

/-! ### Mathlib's map of absolute Galois groups on separable closures -/

section Embedding

variable {K L : Type*} [Field K] [Field L]

/-- **`Field.absoluteGaloisGroup.map f` is restriction along an embedding of algebraic closures**:
there is a ring homomorphism `ι : Kᵃˡᵍ → Lᵃˡᵍ` extending `f : K → L` that intertwines the image of
`g ∈ G_L` in `G_K` with `g`. -/
theorem exists_ringHom_absoluteGaloisGroup_map (f : K →+* L) :
    ∃ ι : AlgebraicClosure K →+* AlgebraicClosure L,
      (∀ c : K, ι (algebraMap K (AlgebraicClosure K) c) =
        algebraMap L (AlgebraicClosure L) (f c)) ∧
      ∀ (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        ι (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (Field.absoluteGaloisGroup.map f g) x) =
          DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (ι x) := by
  -- These are the instances with which Mathlib defines `Field.absoluteGaloisGroup.map f`.
  let : Algebra K L := f.toAlgebra
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := ι.toAlgebra
  exact ⟨ι, fun c ↦ (ι.commutes c).trans (IsScalarTower.algebraMap_apply K L _ c),
    absoluteGaloisGroup_mapOfAlgebra_commutes K L⟩

variable (K L) [Algebra K L]

/-- **Mathlib's map of absolute Galois groups, read on separable closures**: for a field extension
`L/K` there is an embedding `τ : Kˢ →ₐ[K] Lˢ` such that the restriction to `Kˢ` of the image of
`g ∈ G_L` under `Field.absoluteGaloisGroup.map (algebraMap K L)` is the image under
`absoluteGaloisGroupMap τ` of the restriction of `g` to `Lˢ`. -/
theorem exists_absoluteGaloisGroupMap_eq_map :
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure L, ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map (algebraMap K L) g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L g) := by
  obtain ⟨ι, hιK, hι⟩ := exists_ringHom_absoluteGaloisGroup_map (algebraMap K L)
  let ιK : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { ι with
      commutes' := fun c ↦ (hιK c).trans (IsScalarTower.algebraMap_apply K L _ c).symm }
  -- `ι` carries separable elements over `K` to separable elements over `L`.
  have hsep (x : SeparableClosure K) :
      ιK (x : AlgebraicClosure K) ∈ separableClosure L (AlgebraicClosure L) := by
    have hx : IsSeparable K (x : AlgebraicClosure K) := mem_separableClosure_iff.1 x.property
    have hx' : IsSeparable K (ιK (x : AlgebraicClosure K)) := by
      rw [IsSeparable, minpoly.algHom_eq ιK ιK.injective]
      exact hx
    exact mem_separableClosure_iff.2 (hx'.tower_top L)
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L :=
    { toFun x := ⟨ιK (x : AlgebraicClosure K), hsep x⟩
      map_one' := Subtype.ext (map_one ιK)
      map_mul' x y := Subtype.ext (map_mul ιK (x : AlgebraicClosure K) y)
      map_zero' := Subtype.ext (map_zero ιK)
      map_add' x y := Subtype.ext (map_add ιK (x : AlgebraicClosure K) y)
      commutes' c := Subtype.ext (ιK.commutes c) }
  refine ⟨τ, fun g ↦ ((absoluteGaloisGroupMap_eq_iff τ).2 fun x ↦ Subtype.ext ?_).symm⟩
  exact (coe_absoluteGaloisGroupRestrictEquiv_apply L g (τ x)).trans <|
    (hι g x).symm.trans
      (congrArg ι (coe_absoluteGaloisGroupRestrictEquiv_apply K _ x).symm)

end Embedding

/-! ### Classes of the kernel in degree two -/

section DegreeTwo

attribute [local instance] TopRep.distribMulAction

variable {K : Type u} [Field K] {V : Type v} (E : V → Type u) [∀ v, Field (E v)]
  [∀ v, Algebra K (E v)]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]

/-- **A class of the Tate–Shafarevich kernel dies on the explicit local model.** Let `x` be a class
in `H²(Gal(Kˢ/K), M)` whose image in `H²(G_K, M)` lies in the Tate–Shafarevich kernel of a family
of extensions `E v` of `K`. Let `τ : Kˢ → (E v)ˢ` be an embedding that realizes the localization
map at `v` (`exists_absoluteGaloisGroupMap_eq_map`), and `f : M → N` an additive map to a discrete
`Gal((E v)ˢ/E v)`-module, equivariant along `absoluteGaloisGroupMap τ`. Then the pullback of `x`
along `absoluteGaloisGroupMap τ` and `f` is zero. -/
theorem explicitMap2_eq_zero_of_mem_tateShafarevich {x : H2 (AbsoluteGaloisGroup K) M}
    (hx : galRepOfModuleH2Equiv ℤ K M x ∈
      _root_.ContinuousCohomology.tateShafarevich E (galRepOfModule ℤ K M) 2)
    (v : V) {τ : SeparableClosure K →ₐ[K] SeparableClosure (E v)}
    (hτ : ∀ g : Field.absoluteGaloisGroup (E v),
      absoluteGaloisGroupRestrictEquiv K
          (Field.absoluteGaloisGroup.map (algebraMap K (E v)) g) =
        absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv (E v) g))
    {N : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup (E v)) N]
    [ContinuousSMul (AbsoluteGaloisGroup (E v)) N] (f : M →+ N)
    (hf : ∀ (g : AbsoluteGaloisGroup (E v)) (m : M),
      f (absoluteGaloisGroupMap τ g • m) = g • f m) :
    explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup (E v)) N
      (absoluteGaloisGroupMap τ) f continuous_of_discreteTopology hf x = 0 := by
  let φ : Field.absoluteGaloisGroup (E v) →ₜ* Field.absoluteGaloisGroup K :=
    Field.absoluteGaloisGroup.map (algebraMap K (E v))
  let X : TopRep ℤ (Field.absoluteGaloisGroup K) := galRepOfModule ℤ K M
  -- `Y` is `M` with the action of `G_{E v}` through `φ`, the coefficients of the localization map.
  let Y : TopRep ℤ (Field.absoluteGaloisGroup (E v)) :=
    TopRep.res (φ : Field.absoluteGaloisGroup (E v) →* Field.absoluteGaloisGroup K) X
  have : DiscreteTopology Y.V := inferInstanceAs (DiscreteTopology X.V)
  have hY : IsSmoothDiscrete ℤ Y := (isSmoothDiscrete_galRepOfModule ℤ K M).res φ.continuous
  have : ContinuousSMul (Field.absoluteGaloisGroup (E v)) Y.V := hY.continuousSMul
  let e : M ≃+ X.V := galRepOfModuleEquiv ℤ K M
  let i : X.V →+ Y.V := AddMonoidHom.id X.V
  let r := (absoluteGaloisGroupRestrictEquiv K).toContinuousMonoidHom
  let s := (absoluteGaloisGroupRestrictEquiv (E v)).symm.toContinuousMonoidHom
  have hs (h : AbsoluteGaloisGroup (E v)) :
      absoluteGaloisGroupRestrictEquiv K (φ (s h)) = absoluteGaloisGroupMap τ h :=
    (hτ (s h)).trans (congrArg _ ((absoluteGaloisGroupRestrictEquiv (E v)).apply_symm_apply h))
  have h₀ (g : Field.absoluteGaloisGroup K) (m : M) : e.toAddMonoidHom (r g • m) =
      g • e.toAddMonoidHom m :=
    (galRepOfModuleEquiv_smul ℤ K M g m).trans (TopRep.distribMulAction_smul _ g _).symm
  have h₁ (g : Field.absoluteGaloisGroup (E v)) (m : X.V) : i (φ g • m) = g • i m := rfl
  -- The localization of `x` vanishes on the explicit model over `G_{E v}`.
  have hloc : explicitMap2 (Field.absoluteGaloisGroup K) X.V (Field.absoluteGaloisGroup (E v)) Y.V
      φ i continuous_of_discreteTopology h₁
      (explicitMap2 (AbsoluteGaloisGroup K) M (Field.absoluteGaloisGroup K) X.V r e.toAddMonoidHom
        continuous_of_discreteTopology h₀ x) = 0 := by
    rw [galRepOfModuleH2Equiv_apply] at hx
    exact Y.explicitH2AddEquivContinuousCohomologyOfDiscrete.injective <| Eq.trans
      (X.explicitH2AddEquivContinuousCohomologyOfDiscrete_map Y φ (𝟙 _) i (fun _ ↦ rfl) _).symm <|
        ((_root_.ContinuousCohomology.mem_tateShafarevich E X 2 _).1 hx v).trans (map_zero _).symm
  -- Return from `G_{E v}` to `Gal((E v)ˢ/E v)`, and from `M` to `N` along `f`.
  let q : Y.V →+ N := f.comp (e.symm.toAddMonoidHom : X.V →+ M)
  have hqe (m : M) : q (i (e m)) = f m := congrArg f (e.symm_apply_apply m)
  have h₂ (h : AbsoluteGaloisGroup (E v)) (m : Y.V) : q (s h • m) = h • q m := by
    obtain ⟨m, rfl⟩ : ∃ m₀ : M, i (e m₀) = m := e.surjective m
    have hact : s h • i (e m) = i (e (absoluteGaloisGroupMap τ h • m)) :=
      congrArg i ((h₀ (φ (s h)) m).symm.trans (congrArg (fun k ↦ e (k • m)) (hs h)))
    rw [hact, hqe, hqe, hf]
  have h₀₁ := r.comp_map_smul φ e.toAddMonoidHom i h₀ h₁
  have hsplit := (explicitMap2_congr_of_eq (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup (E v)) N
    (absoluteGaloisGroupMap τ) ((r.comp φ).comp s) f (q.comp (i.comp e.toAddMonoidHom))
    (hf := continuous_of_discreteTopology) (hq := continuous_of_discreteTopology)
    (hφ := hf) (hψ := (r.comp φ).comp_map_smul s _ q h₀₁ h₂)
    (ContinuousMonoidHom.ext fun h ↦ (hs h).symm) (AddMonoidHom.ext fun m ↦ (hqe m).symm)).trans
      (explicitMap2_comp (AbsoluteGaloisGroup K) M (Field.absoluteGaloisGroup (E v)) Y.V
        (r.comp φ) (i.comp e.toAddMonoidHom) continuous_of_discreteTopology h₀₁
        (AbsoluteGaloisGroup (E v)) N s q continuous_of_discreteTopology h₂)
  have hsplit' := explicitMap2_comp (AbsoluteGaloisGroup K) M (Field.absoluteGaloisGroup K) X.V
    r e.toAddMonoidHom continuous_of_discreteTopology h₀ (Field.absoluteGaloisGroup (E v)) Y.V
    φ i continuous_of_discreteTopology h₁
  rw [hsplit, AddMonoidHom.comp_apply, hsplit', AddMonoidHom.comp_apply, hloc, map_zero]

end DegreeTwo

end TauCeti
