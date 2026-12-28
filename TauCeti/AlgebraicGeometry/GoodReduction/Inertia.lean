/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Kummer
public import TauCeti.AlgebraicGeometry.GoodReduction.AbelianVariety
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
import TauCeti.AlgebraicGeometry.AbelianScheme.Inertia
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.FiniteLevel
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.GaloisAction
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic

/-!
# Inertia and division points of abelian varieties with good reduction

Let `L` be a nonarchimedean local field, `A` an abelian variety over `L` with good reduction, and
`n` an integer that is nonzero in the residue field of `L`. An element `τ` of the inertia group of
`L` fixes every point `P` of `A` over the separable closure for which it fixes `n • P`. In
particular inertia acts trivially on the points killed by `n`.

It follows that, for a homomorphism `φ : A ⟶ B` that divides `[n]`, for instance an isogeny whose
degree is nonzero in the residue field, every class of `H¹(G_L, A(Lˢ)[φ])` that vanishes in
`H¹(G_L, A(Lˢ))` is unramified. These classes form the local Kummer condition at `L`.

The statements over the separable closure are for an abelian variety over a subfield `K` of `L`
whose base change to `L` has good reduction, so that they apply to the completions of a number
field.

## Main results

* `AbelianVariety.HasGoodModel.exists_injective_monoidHom`: the points of `A` over extensions of
  the ground field embed into the points of a good model.
* `AbelianVariety.HasGoodModel.map_eq_self_of_zsmul_map_eq`: the statement for an endomorphism of
  the fraction field of a valuation ring over the base of a good model.
* `AbelianVariety.HasGoodModel.map_eq_self_of_mem_inertiaSubgroup`: the statement for points over
  the algebraic closure of a local field.
* `AbelianVariety.smul_eq_self_of_mem_separableClosureInertiaSubgroup`: the statement for the
  Galois module `A(Lˢ)`.
* `AbelianVariety.smul_kerCoeff_eq_self`: inertia acts trivially on `A(Lˢ)[φ]`.
* `AbelianVariety.localKummerCondition_le_unramifiedH1`: the local Kummer condition consists of
  unramified classes.

## References

* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968),
  492–517, §1.
* J. S. Milne, *Arithmetic Duality Theorems*, I, §6.
-/

public section

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology

universe u

/-! ### Endomorphisms acting trivially on a residue field -/

section ValuationRing

variable {K : Type u} [Field K] {A : AbelianVariety K} {R : Type u} [CommRing R] [Algebra R K]

/-- **The points of a variety with good reduction as points of the good model.** Let `A` be an
abelian variety over `K` with good reduction over `R`. There is an abelian scheme `𝒜` over `R` such
that, for every extension `M` of `K`, the group of `M`-valued points of `A` embeds into that of `𝒜`,
compatibly with the endomorphisms of `M` over `K`. -/
theorem HasGoodModel.exists_injective_monoidHom (h : A.HasGoodModel R) :
    ∃ 𝒜 : AbelianScheme (Spec (.of R)), ∀ (M : Type u) [Field M] [Algebra K M] [Algebra R M]
      [IsScalarTower R K M],
      ∃ Φ : (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M))) ⟶ A.toOver) →*
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R M))) ⟶ 𝒜.toOver),
        Function.Injective Φ ∧ ∀ (σ : M →ₐ[K] M) p,
          Φ (specOverMap σ ≫ p) = specOverMap (σ.restrictScalars R) ≫ Φ p := by
  obtain ⟨𝒜, ⟨e⟩⟩ := (hasGoodModel_def R A).1 h
  let s := Spec.map (CommRingCat.ofHom (algebraMap R K))
  -- the base change of `𝒜` as a group scheme over `K`
  let G : Grp (Over (Spec (.of K))) := (Over.pullback s).mapGrp.obj (Grp.mk 𝒜.toOver)
  let i : A.toOver ⟶ G.X := e.inv
  have : Mono i := inferInstanceAs (Mono e.inv)
  -- the structure morphism of `G.X` is by definition the second projection of the pullback
  have : IsSeparated G.X.hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd 𝒜.toOver.hom s))
  -- the isomorphism `i` of schemes need not respect the group laws, but its translate `g` that
  -- preserves the unit is a homomorphism
  obtain ⟨g, ⟨_, hgi⟩, -⟩ := existsUnique_isMonHom_comp_leftTranslation_hom_eq_of_flat
    (fun V ↦ A.toOver.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral V) i
  have : Mono g := mono_of_mono_fac hgi
  refine ⟨𝒜, fun M _ _ _ _ ↦ ?_⟩
  let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M)))
  let Φ₀ := GroupScheme.baseChangePointMulEquivOfIso s (Grp.mk 𝒜.toOver) (T := T)
    (overMapObjOverMkIsoOverMk R K M).symm
  let Φ : (T ⟶ A.toOver) →* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R M))) ⟶ 𝒜.toOver) :=
    Φ₀.toMonoidHom.comp (IsMonHom.monoidHom g T)
  have hΦ (p : T ⟶ A.toOver) :
      (Φ p).left = p.left ≫ g.left ≫ Limits.pullback.fst 𝒜.toOver.hom s := by
    -- `Φ p` is `Φ₀ (p ≫ g)` by definition, and the isomorphism of test schemes is the identity on
    -- `Spec M`
    refine (GroupScheme.baseChangePointMulEquivOfIso_apply_left s (Grp.mk 𝒜.toOver)
      (overMapObjOverMkIsoOverMk R K M).symm (p ≫ g)).trans ?_
    rw [Iso.symm_hom, overMapObjOverMkIsoOverMk_inv_left, Over.comp_left]
    exact (Category.id_comp _).trans (Category.assoc _ _ _)
  refine ⟨Φ, fun p q hpq ↦ (cancel_mono g).1 (Φ₀.injective hpq),
    fun σ p ↦ Over.OverMorphism.ext ?_⟩
  rw [hΦ, Over.comp_left, Over.comp_left, hΦ, specOverMap_left, specOverMap_left]
  -- `σ.restrictScalars R` and `σ` have the same underlying ring homomorphism
  exact Category.assoc _ _ _

/-- **Inertia fixes division points at good reduction.** Let `A` be an abelian variety over `K`
with good reduction over `R`, and `n` an integer that is a unit in `R`. Let `M` be an extension of
`K` that is the fraction field of a valuation ring `O` over `R`, and `σ` an endomorphism of `M` over
`K` that restricts to an endomorphism of `O` acting trivially on the residue field. If `σ` fixes
`n • P`, for a point `P` of `A` over `M`, then `σ` fixes `P`. -/
theorem HasGoodModel.map_eq_self_of_zsmul_map_eq (h : A.HasGoodModel R) {n : ℤ}
    (hn : IsUnit (n : R)) {O M : Type u} [CommRing O] [IsDomain O] [ValuationRing O] [Field M]
    [Algebra O M] [IsFractionRing O M] [Algebra R O] [Algebra R M] [IsScalarTower R O M]
    [Algebra K M] [IsScalarTower R K M] (σ : M →ₐ[K] M) (σO : O →ₐ[R] O)
    (hσ : ∀ y, σ (algebraMap O M y) = algebraMap O M (σO y))
    (hres : ∀ y, σO y - y ∈ IsLocalRing.maximalIdeal O) {P : A.Points M}
    (hP : n • Points.map σ P = n • P) : Points.map σ P = P := by
  obtain ⟨𝒜, h𝒜⟩ := h.exists_injective_monoidHom
  obtain ⟨Φ, hΦ, hΦσ⟩ := h𝒜 M
  -- `σ P / P` is killed by `n`
  have hP' : ((specOverMap σ ≫ P.toMul) / P.toMul) ^ n = 1 := by
    have h0 : n • (Points.map σ P - P) = 0 := by rw [zsmul_sub, hP, sub_self]
    have h1 := congrArg Additive.toMul h0
    rwa [toMul_zsmul, toMul_sub, toMul_zero, Points.toMul_map] at h1
  have key : specOverMap (σ.restrictScalars R) ≫ Φ P.toMul = Φ P.toMul := by
    refine 𝒜.specOverMap_comp_eq_self_of_zpow_eq_one hn (σ.restrictScalars R) σO hσ hres ?_
    rw [← hΦσ, ← map_div, ← map_zpow, hP', map_one]
  refine Additive.toMul.injective ?_
  rw [Points.toMul_map]
  exact hΦ ((hΦσ _ _).trans key)

end ValuationRing

/-! ### Local fields -/

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : AbelianVariety F} {n : ℤ}

/-- **Inertia fixes division points at good reduction**, over the algebraic closure of a
nonarchimedean local field `F`. Let `A` be an abelian variety over `F` with good reduction, and `n`
an integer that is nonzero in the residue field. An element of the inertia subgroup of
`Gal(F^{alg} / F)` that fixes `n • P` fixes the point `P`. -/
theorem HasGoodModel.map_eq_self_of_mem_inertiaSubgroup (h : A.HasGoodModel 𝒪[F])
    (hn : (n : 𝓀[F]) ≠ 0) {σ : Gal(AlgebraicClosure F/F)} (hσ : σ ∈ inertiaSubgroup F)
    {P : A.Points (AlgebraicClosure F)} (hP : n • Points.map σ.toAlgHom P = n • P) :
    Points.map σ.toAlgHom P = P := by
  -- `P` is defined over a finite normal subextension `M`, which is a local field
  obtain ⟨M, _, _, Q, rfl⟩ := Points.exists_finiteDimensional_normal_map_val_eq P
  let := finiteIntermediateFieldValuativeRel F (AlgebraicClosure F) M
  let := finiteIntermediateFieldTopology F (AlgebraicClosure F) M
  have := finiteIntermediateField_isNonarchimedeanLocalField F (AlgebraicClosure F) M
  have := finiteIntermediateField_valuativeExtension F (AlgebraicClosure F) M
  -- on `M`, `σ` acts through its restriction `τ`, which lies in the inertia group of `M / F`
  set τ := σ.restrictNormal M with hτ_def
  have hτ := restrictNormal_mem_lowerRamificationGroup_zero M hσ
  rw [Points.map_map_val_eq_map_val_map_restrictNormal, ← hτ_def] at hP ⊢
  have hQ : n • Points.map τ.toAlgHom Q = n • Q :=
    Points.map_injective M.val (by rw [map_zsmul, map_zsmul]; exact hP)
  -- the map `𝒪[F] → 𝒪[M]` is the restriction of `F → M` by definition
  have : IsScalarTower 𝒪[F] 𝒪[M] M := .of_algebraMap_eq fun _ ↦ rfl
  have hn' : IsUnit (n : 𝒪[F]) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rwa [map_intCast])
  refine congrArg (Points.map M.val) (h.map_eq_self_of_zsmul_map_eq hn' (O := 𝒪[M]) τ.toAlgHom
    τ.integerRingEquiv.toAlgHom (fun y ↦ (τ.coe_integerRingEquiv_apply y).symm)
    (fun y ↦ ?_) hQ)
  have hy := LocalFieldsRamification.mem_lowerRamificationGroup_iff.1 hτ y
  rw [zero_add, Int.toNat_one, pow_one, ← AlgEquiv.integerRingEquiv_apply] at hy
  exact hy

/-- **Inertia fixes division points at good reduction**, over the separable closure of a
nonarchimedean local field `F`: an element of the inertia subgroup of `G_F` that fixes `n • P`
fixes `P`. -/
theorem HasGoodModel.smul_eq_self_of_mem_separableClosureInertiaSubgroup
    (h : A.HasGoodModel 𝒪[F]) (hn : (n : 𝓀[F]) ≠ 0) {τ : AbsoluteGaloisGroup F}
    (hτ : τ ∈ separableClosureInertiaSubgroup F) {P : A.PointCoeff F}
    (hP : n • τ • P = n • P) : τ • P = P := by
  obtain ⟨P, rfl⟩ := (A.pointCoeffEquiv F).surjective P
  obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv F).surjective τ
  have hσ := absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff.1 hτ
  -- compare with the points over the algebraic closure
  let j : SeparableClosure F →ₐ[F] AlgebraicClosure F :=
    (separableClosure F (AlgebraicClosure F)).val
  have hj (Q : A.Points (SeparableClosure F)) :
      Points.map j (Points.map
        ((absoluteGaloisGroupRestrictEquiv F σ).toAlgHom.restrictScalars F) Q) =
        Points.map σ.toAlgHom (Points.map j Q) := by
    rw [Points.map_map, Points.map_map]
    exact Points.map_congr (fun x ↦ coe_absoluteGaloisGroupRestrictEquiv_apply F σ x) Q
  rw [smul_pointCoeffEquiv] at hP ⊢
  have hP₀ : n • Points.map ((absoluteGaloisGroupRestrictEquiv F σ).toAlgHom.restrictScalars F) P =
      n • P :=
    (A.pointCoeffEquiv F).injective (by rw [map_zsmul, map_zsmul]; exact hP)
  have hP' := congrArg (Points.map j) hP₀
  rw [map_zsmul, map_zsmul, hj] at hP'
  refine congrArg _ (Points.map_injective j ?_)
  rw [hj]
  exact h.map_eq_self_of_mem_inertiaSubgroup hn hσ hP'

end LocalField

/-! ### The Galois module of an abelian variety over a subfield -/

section Tower

variable {K : Type u} [Field K] {A B : AbelianVariety K} {L : Type u} [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] {n : ℤ}

/-- **Inertia fixes division points at good reduction.** Let `A` be an abelian variety over `K`
whose base change to a nonarchimedean local field `L` has good reduction, and `n` an integer that is
nonzero in the residue field of `L`. An element of the inertia subgroup of `G_L` that fixes `n • P`,
for `P` in `A(Lˢ)`, fixes `P`. -/
theorem smul_eq_self_of_mem_separableClosureInertiaSubgroup
    (h : (A.baseChange L).HasGoodModel 𝒪[L]) (hn : (n : 𝓀[L]) ≠ 0) {τ : AbsoluteGaloisGroup L}
    (hτ : τ ∈ separableClosureInertiaSubgroup L) {P : A.PointCoeff L}
    (hP : n • τ • P = n • P) : τ • P = P := by
  obtain ⟨Q, rfl⟩ := (PointCoeff.baseChangeEquiv A L).surjective P
  rw [← PointCoeff.baseChangeEquiv_smul] at hP ⊢
  exact congrArg _ (h.smul_eq_self_of_mem_separableClosureInertiaSubgroup hn hτ
    ((PointCoeff.baseChangeEquiv A L).injective (by rw [map_zsmul, map_zsmul]; exact hP)))

variable {φ : A ⟶ B} {ψ : B ⟶ A}

/-- **Inertia acts trivially on the kernel of an isogeny at good reduction**, away from the residue
characteristic: if the base change of `A` to `L` has good reduction and `φ ≫ ψ = [n]` with `n`
nonzero in the residue field of `L`, the inertia subgroup of `G_L` fixes `A(Lˢ)[φ]`. -/
theorem smul_kerCoeff_eq_self (h : (A.baseChange L).HasGoodModel 𝒪[L]) (hn : (n : 𝓀[L]) ≠ 0)
    (hφ : φ ≫ ψ = mulBy A n) (τ : separableClosureInertiaSubgroup L) (P : KerCoeff L φ) :
    (τ : AbsoluteGaloisGroup L) • P = P := by
  refine Subtype.ext ?_
  rw [DistribMulActionHom.coe_smul_ker]
  refine smul_eq_self_of_mem_separableClosureInertiaSubgroup h hn τ.property ?_
  rw [smul_comm n, zsmul_coe_kerCoeff_eq_zero hφ, smul_zero]

/-- **At good reduction, away from the residue characteristic, the local Kummer condition consists
of unramified classes.** If the base change of `A` to `L` has good reduction and `φ ≫ ψ = [n]` with
`n` nonzero in the residue field of `L`, every class of `H¹(G_L, A(Lˢ)[φ])` that vanishes in
`H¹(G_L, A(Lˢ))` is unramified. -/
theorem localKummerCondition_le_unramifiedH1 (h : (A.baseChange L).HasGoodModel 𝒪[L])
    (hn : (n : 𝓀[L]) ≠ 0) (hφ : φ ≫ ψ = mulBy A n) :
    localKummerCondition L φ ≤ unramifiedH1 L (KerCoeff L φ) := by
  intro x hx
  induction x using QuotientAddGroup.induction_on with | H z => ?_
  -- the cocycle `z` is the coboundary of a point `Q` of `A` over `Lˢ`
  obtain ⟨Q, hQ⟩ := (explicitCoeff1_eq_zero_iff _ _ _ _ z).1 (mem_localKummerCondition_iff.1 hx)
  have hQ' (g : AbsoluteGaloisGroup L) :
      g • Q - Q = ((z : AbsoluteGaloisGroup L → KerCoeff L φ) g : A.PointCoeff L) :=
    (hQ g).trans (DistribMulActionHom.kerSubtype_apply _ _)
  -- inertia fixes `n • Q`, hence `Q`
  refine mk_mem_unramifiedH1_of_forall_mem_separableClosureInertiaSubgroup fun τ hτ ↦
    Subtype.ext ?_
  have hτQ : τ • Q = Q := by
    refine smul_eq_self_of_mem_separableClosureInertiaSubgroup h hn hτ (sub_eq_zero.1 ?_)
    rw [← zsmul_sub, hQ', zsmul_coe_kerCoeff_eq_zero hφ]
  rw [← hQ', hτQ, sub_self, AddSubgroup.coe_zero]

end Tower

end TauCeti.AlgebraicGeometry.AbelianVariety
