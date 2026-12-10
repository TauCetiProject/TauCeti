/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.Relative.Map
public import TauCeti.Algebra.Lie.SemiDirect.Basic

/-!
# The relative complex of a semidirect sum

Let `L` be a Lie algebra over a commutative ring `R` and `M` an `L`-module. If a second Lie
algebra `L'` acts on `L` by derivations and on `M` compatibly (`IsLieTower L' L L` and
`IsLieTower L' L M`), then `L'` acts on the Chevalley–Eilenberg complex of `L` by chain maps
(`lie_d`), so the `L'`-invariant cochains form a subcomplex `C^•(L, M)^{L'}`
(`invariantCochainComplex`). The main instance is an ideal `𝔫` of a Lie algebra `𝔤` with the
adjoint action of a Lie subalgebra `𝔯`.

Restricting cochains of `𝔤` to an ideal `𝔫` maps the relative complex `C^•(𝔤, 𝔯; M)` to
`C^•(𝔫, M)^𝔯` (`relativeCochainComplexRestrict`). When `𝔤 = 𝔯 ⋉ 𝔫` is an internal semidirect sum,
that is, when the underlying submodules of `𝔫` and `𝔯` are complementary, this is an isomorphism
of complexes (`relativeCochainComplexIsoInvariant`), and so induces
`Hⁿ(𝔤, 𝔯; M) ≅ Hⁿ(C^•(𝔫, M)^𝔯)` (`relativeCohomologyIsoInvariant`). The inverse extends an
invariant cochain of `𝔫` by precomposing with the projection `𝔤 → 𝔫` along `𝔯`, which is a map of
`𝔯`-modules (`LieIdeal.projection_lie`); the extension vanishes as soon as one argument lies in
`𝔯`, and it is `𝔯`-invariant because the projection is equivariant.

This is the first step of the Hochschild–Serre reduction: when `𝔯` is moreover semisimple and
finite-dimensional over a field of characteristic zero and `M` is locally finite, taking
`𝔯`-invariants commutes with cohomology, and the isomorphism becomes `Hⁿ(𝔤, 𝔯; M) ≅ Hⁿ(𝔫, M)^𝔯`
(Hochschild and Serre, §II).

## Main definitions

* `TauCeti.LieModule.Cohomology.invariantCochainComplex`: the subcomplex of cochains invariant
  under a Lie algebra acting by derivations.
* `TauCeti.LieModule.Cohomology.relativeCochainComplexRestrict`: restriction of relative cochains
  to an ideal, as a map of complexes `C^•(𝔤, 𝔯; M) ⟶ C^•(𝔫, M)^𝔯`.
* `TauCeti.LieModule.Cohomology.relativeCochainsRestrictEquiv`: for a semidirect sum, restriction
  to the ideal as a linear equivalence from relative cochains onto invariant cochains of the ideal.
* `TauCeti.LieModule.Cohomology.relativeCochainComplexIsoInvariant`: the isomorphism of
  complexes `C^•(𝔤, 𝔯; M) ≅ C^•(𝔫, M)^𝔯`.
* `TauCeti.LieModule.Cohomology.relativeCohomologyIsoInvariant`: the induced isomorphism on
  cohomology.

## Main results

* `TauCeti.LieModule.Cohomology.d_mem_maxTrivSubmodule`: the differential preserves invariant
  cochains.
* `TauCeti.LieModule.Cohomology.isIso_relativeCochainComplexRestrict`: for a semidirect sum,
  restriction to the ideal is an isomorphism of complexes.

## References

* G. Hochschild and J.-P. Serre, *Cohomology of Lie algebras*, Ann. of Math. 57 (1953), 591–603,
  §II.
-/

public section

open AlternatingMap CategoryTheory

namespace TauCeti.LieModule.Cohomology

/-! ### The invariant subcomplex -/

section Invariant

variable (R : Type*) [CommRing R] (L : Type*) [LieRing L] [LieAlgebra R L]
  (M : Type*) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  (L' : Type*) [LieRing L'] [LieAlgebra R L'] [LieRingModule L' L] [LieModule R L' L]
  [LieRingModule L' M] [LieModule R L' M] [IsLieTower L' L L] [IsLieTower L' L M]

variable {R L M L'} in
/-- **The differential preserves invariant cochains**, for a Lie algebra `L'` acting on `L` by
derivations and on `M` compatibly. -/
theorem d_mem_maxTrivSubmodule {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M}
    (hω : ω ∈ LieModule.maxTrivSubmodule R L' (L [⋀^Fin n]→ₗ[R] M)) :
    d R L M n ω ∈ LieModule.maxTrivSubmodule R L' (L [⋀^Fin (n + 1)]→ₗ[R] M) := fun x ↦ by
  rw [lie_d, hω x, _root_.map_zero]

/-- The subcomplex `C^•(L, M)^{L'}` of the Chevalley–Eilenberg complex consisting of the cochains
invariant under a Lie algebra `L'` acting on `L` by derivations and on `M` compatibly. -/
noncomputable abbrev invariantCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  cochainSubcomplex (fun n ↦ (LieModule.maxTrivSubmodule R L' (L [⋀^Fin n]→ₗ[R] M)).toSubmodule)
    fun _ _ ↦ d_mem_maxTrivSubmodule

end Invariant

/-! ### Relative cochains of a semidirect sum -/

section SemiDirect

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {I : LieIdeal R L} {H : LieSubalgebra R L}

/-- Restricting a cochain to an ideal intertwines the actions of a Lie subalgebra. -/
theorem cochainMap_incl_lie {n : ℕ} (y : H) (ω : L [⋀^Fin n]→ₗ[R] M) :
    cochainMap LinearMap.id I.incl n ⁅y, ω⁆ = ⁅y, cochainMap LinearMap.id I.incl n ω⁆ := by
  ext v
  simp only [cochainMap_apply, LieSubalgebra.coe_bracket_of_module, lie_apply, LinearMap.id_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ω ?_
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [Function.update_of_ne hji]

/-- Restricting an invariant cochain of `L` to an ideal gives an invariant cochain. -/
theorem cochainMap_incl_mem_maxTrivSubmodule {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M}
    (hω : ω ∈ LieModule.maxTrivSubmodule R H (L [⋀^Fin n]→ₗ[R] M)) :
    cochainMap LinearMap.id I.incl n ω ∈ LieModule.maxTrivSubmodule R H (I [⋀^Fin n]→ₗ[R] M) :=
  fun y ↦ by rw [← cochainMap_incl_lie, hω y, _root_.map_zero]

variable (h : IsCompl I.toSubmodule H.toSubmodule)

variable {h} in
/-- Extending an invariant cochain of the ideal by precomposition with the projection along the
complement gives a relative cochain. -/
theorem compLinearMap_projectionOnto_mem_relativeCochains {n : ℕ} {ω : I [⋀^Fin n]→ₗ[R] M}
    (hω : ω ∈ LieModule.maxTrivSubmodule R H (I [⋀^Fin n]→ₗ[R] M)) :
    ω.compLinearMap (I.toSubmodule.projectionOnto H.toSubmodule h) ∈
      relativeCochains R M H n := by
  refine mem_relativeCochains_iff.mpr ⟨fun v i hv ↦ ω.map_coord_zero i ?_, fun y hy ↦ ?_⟩
  · exact Submodule.projectionOnto_apply_of_mem_right h hv
  -- The projection is a map of `H`-modules, so it intertwines the actions of `y` on cochains.
  · have := compLinearMap_lie_eq_compAlternatingMap_lie (x := (⟨y, hy⟩ : H)) (y := (⟨y, hy⟩ : H))
      (M := I) (g := I.toSubmodule.projectionOnto H.toSubmodule h) (f := LinearMap.id)
      (ω := ω) (ω' := ω.compLinearMap (I.toSubmodule.projectionOnto H.toSubmodule h))
      (fun m ↦ Subtype.ext ((Submodule.coe_projectionOnto_apply h _).trans
        ((LieIdeal.projection_lie h ⟨y, hy⟩ m).trans
          (congrArg _ (Submodule.coe_projectionOnto_apply h m).symm))))
      (fun _ ↦ rfl) (by ext; simp)
    have h0 :
        ⁅(⟨y, hy⟩ : H), ω⁆.compLinearMap (I.toSubmodule.projectionOnto H.toSubmodule h) = 0 := by
      rw [show ⁅(⟨y, hy⟩ : H), ω⁆ = 0 from hω ⟨y, hy⟩, zero_compLinearMap]
    refine Eq.trans (AlternatingMap.ext fun v ↦ ?_) h0
    have hv := congr($this v)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply] at hv
    exact hv.symm

variable {h} in
/-- Restricting a relative cochain to the ideal and extending back along the projection recovers
it. -/
theorem compLinearMap_projectionOnto_cochainMap_incl {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M}
    (hω : ω ∈ relativeCochains R M H n) :
    (cochainMap LinearMap.id I.incl n ω).compLinearMap
      (I.toSubmodule.projectionOnto H.toSubmodule h) = ω := by
  obtain ⟨η, rfl⟩ := exists_compLinearMap_mk'_eq hω
  ext v
  simp only [compLinearMap_apply, cochainMap_apply, LinearMap.id_apply]
  congr 1
  funext i
  refine (Submodule.Quotient.eq _).mpr ?_
  rw [LieIdeal.incl_apply, Submodule.coe_projectionOnto_apply, ← neg_sub,
    ← Submodule.projection_eq_self_sub_projection]
  exact neg_mem (Submodule.projection_apply_mem h.symm _)

omit [LieRingModule L M] [LieModule R L M] in
/-- Extending a cochain of the ideal along the projection and restricting back recovers it. -/
theorem cochainMap_incl_compLinearMap_projectionOnto {n : ℕ}
    (ω : I [⋀^Fin n]→ₗ[R] M) :
    cochainMap LinearMap.id I.incl n
      (ω.compLinearMap (I.toSubmodule.projectionOnto H.toSubmodule h)) = ω := by
  ext v
  simp only [cochainMap_apply, compLinearMap_apply, LinearMap.id_apply]
  congr 1
  funext i
  exact Submodule.projectionOnto_apply_left h (v i)

variable (R M)

/-- **Relative cochains of a semidirect sum are the invariant cochains of the ideal.** If `L` is
the internal semidirect sum of an ideal `I` and a Lie subalgebra `H`, restricting cochains to `I`
is a linear equivalence from the relative cochains of `(L, H)` onto the `H`-invariant cochains of
`I`; its inverse precomposes with the projection onto `I` along `H`. -/
noncomputable def relativeCochainsRestrictEquiv (n : ℕ) :
    relativeCochains R M H n ≃ₗ[R]
      (LieModule.maxTrivSubmodule R H (I [⋀^Fin n]→ₗ[R] M)).toSubmodule where
  toFun ω := ⟨cochainMap LinearMap.id I.incl n ω, cochainMap_incl_mem_maxTrivSubmodule
    fun y ↦ (mem_relativeCochains_iff.mp ω.property).2 y y.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun ω := ⟨(ω : I [⋀^Fin n]→ₗ[R] M).compLinearMap
    (I.toSubmodule.projectionOnto H.toSubmodule h),
    compLinearMap_projectionOnto_mem_relativeCochains ω.property⟩
  left_inv ω := Subtype.ext (compLinearMap_projectionOnto_cochainMap_incl ω.property)
  right_inv ω := Subtype.ext (cochainMap_incl_compLinearMap_projectionOnto h ω.val)

variable {R M}

@[simp]
theorem coe_relativeCochainsRestrictEquiv_apply {n : ℕ} (ω : relativeCochains R M H n) :
    (relativeCochainsRestrictEquiv R M h n ω : I [⋀^Fin n]→ₗ[R] M) =
      cochainMap LinearMap.id I.incl n ω :=
  (rfl)

@[simp]
theorem coe_relativeCochainsRestrictEquiv_symm_apply {n : ℕ}
    (ω : (LieModule.maxTrivSubmodule R H (I [⋀^Fin n]→ₗ[R] M)).toSubmodule) :
    ((relativeCochainsRestrictEquiv R M h n).symm ω : L [⋀^Fin n]→ₗ[R] M) =
      (ω : I [⋀^Fin n]→ₗ[R] M).compLinearMap (I.toSubmodule.projectionOnto H.toSubmodule h) :=
  (rfl)

variable (R M H I) in
/-- Restriction of cochains to an ideal `I`, as a map of complexes `C^•(L, H; M) ⟶ C^•(I, M)^H`
from the relative complex of `(L, H)` to the `H`-invariant subcomplex of the Chevalley–Eilenberg
complex of `I`. -/
noncomputable def relativeCochainComplexRestrict :
    relativeCochainComplex R M H ⟶ invariantCochainComplex R I M H :=
  cochainSubcomplexMap (e := LinearMap.id) (φ := I.incl) (fun _ _ ↦ by simp) fun _ _ hω ↦
    cochainMap_incl_mem_maxTrivSubmodule fun y ↦ (mem_relativeCochains_iff.mp hω).2 y y.property

/-- The restriction map of complexes is restriction of cochains to the ideal `I`. -/
@[reassoc (attr := simp)]
theorem relativeCochainComplexRestrict_comp_subtype :
    relativeCochainComplexRestrict R M I H ≫ cochainSubcomplexSubtype _ _ =
      cochainSubcomplexSubtype _ _ ≫ cochainComplexMap LinearMap.id I.incl (fun _ _ ↦ rfl) :=
  cochainSubcomplexMap_comp_subtype _ _

/-- In each degree, the restriction map of complexes is the restriction of cochains to `I`. -/
theorem relativeCochainComplexRestrict_f (n : ℕ) :
    (relativeCochainComplexRestrict R M I H).f n =
      ModuleCat.ofHom ((cochainMap LinearMap.id I.incl n).restrict fun _ hω ↦
        cochainMap_incl_mem_maxTrivSubmodule fun y ↦
          (mem_relativeCochains_iff.mp hω).2 y y.property) :=
  cochainSubcomplexMap_f _ _ n

/-- In each degree, the restriction map of complexes restricts a relative cochain to `I`. -/
@[simp]
theorem relativeCochainComplexRestrict_f_apply (n : ℕ) (ω : relativeCochains R M H n) :
    Subtype.val (α := I [⋀^Fin n]→ₗ[R] M) ((relativeCochainComplexRestrict R M I H).f n ω) =
      cochainMap LinearMap.id I.incl n ω.val := by
  rw [relativeCochainComplexRestrict_f]
  rfl

/-- In each degree, the restriction map of complexes is `relativeCochainsRestrictEquiv`. -/
theorem relativeCochainComplexRestrict_f_eq_toModuleIso_hom (n : ℕ) :
    (relativeCochainComplexRestrict R M I H).f n =
      (relativeCochainsRestrictEquiv R M h n).toModuleIso.hom := by
  rw [relativeCochainComplexRestrict_f]
  rfl

include h in
/-- If `L` is the internal semidirect sum of the ideal `I` and the Lie subalgebra `H`, restriction
to `I` is an isomorphism of complexes. -/
theorem isIso_relativeCochainComplexRestrict : IsIso (relativeCochainComplexRestrict R M I H) := by
  have (n : ℕ) : IsIso ((relativeCochainComplexRestrict R M I H).f n) := by
    rw [relativeCochainComplexRestrict_f_eq_toModuleIso_hom h n]
    exact Iso.isIso_hom _
  exact HomologicalComplex.Hom.isIso_of_components _

variable (R M)

include h in
/-- **The relative complex of a semidirect sum.** If `L` is the internal semidirect sum of an
ideal `I` and a Lie subalgebra `H`, restricting cochains to `I` is an isomorphism of complexes
`C^•(L, H; M) ≅ C^•(I, M)^H` from the relative complex onto the `H`-invariant subcomplex of the
Chevalley–Eilenberg complex of `I`. -/
noncomputable def relativeCochainComplexIsoInvariant :
    relativeCochainComplex R M H ≅ invariantCochainComplex R I M H :=
  haveI := isIso_relativeCochainComplexRestrict (R := R) (M := M) h
  asIso (relativeCochainComplexRestrict R M I H)

@[simp]
theorem relativeCochainComplexIsoInvariant_hom :
    (relativeCochainComplexIsoInvariant R M h).hom = relativeCochainComplexRestrict R M I H :=
  (rfl)

/-- In each degree, the inverse of `relativeCochainComplexIsoInvariant` extends an invariant
cochain of `I` along the projection onto `I`, as `relativeCochainsRestrictEquiv` does. -/
theorem relativeCochainComplexIsoInvariant_inv_f (n : ℕ) :
    (relativeCochainComplexIsoInvariant R M h).inv.f n =
      (relativeCochainsRestrictEquiv R M h n).toModuleIso.inv :=
  congrArg Iso.inv (Iso.ext (relativeCochainComplexRestrict_f_eq_toModuleIso_hom h n) :
    HomologicalComplex.Hom.isoApp (relativeCochainComplexIsoInvariant R M h) n = _)

/-- **The relative cohomology of a semidirect sum** `Hⁿ(L, H; M) ≅ Hⁿ(C^•(I, M)^H)`, induced by
restricting cochains to the ideal `I`. -/
noncomputable def relativeCohomologyIsoInvariant (n : ℕ) :
    relativeCohomology R M H n ≅ (invariantCochainComplex R I M H).homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (relativeCochainComplexIsoInvariant R M h)

@[simp]
theorem relativeCohomologyIsoInvariant_hom (n : ℕ) :
    (relativeCohomologyIsoInvariant R M h n).hom =
      HomologicalComplex.homologyMap (relativeCochainComplexIsoInvariant R M h).hom n :=
  (rfl)

end SemiDirect

end TauCeti.LieModule.Cohomology
