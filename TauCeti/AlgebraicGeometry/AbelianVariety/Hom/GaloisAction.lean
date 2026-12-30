/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.FieldMap
public import TauCeti.AlgebraicGeometry.Quotient.Affine
public import Mathlib.RepresentationTheory.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Descent
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Tower
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.AlgebraicGeometry.Rigidity.NormalExtension
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# The Galois action on homomorphisms of abelian varieties

Let `A` and `B` be abelian varieties over a field `K` and `L / K` a field extension. The
automorphisms of `L / K` act on the group `Hom(A_L, B_L)`, by conjugation with the automorphisms
`id × Spec σ` of the schemes `A_L = A ×_K Spec L` and `B_L`. Homomorphisms defined over `K` are
fixed. This file proves the converse for normal extensions, and derives the descent of
factorizations up to multiples from an algebraic extension.

* If `L / K` is normal, `Hom(A, B)` is the group of fixed points of `Hom(A_L, B_L)`
  (`exists_hom_baseChange_eq_iff`, `baseChangeEquivFixedPoints`). The extension may be infinite
  or inseparable. For a purely inseparable extension there are no nontrivial automorphisms, and one
  obtains `Hom(A, B) = Hom(A_L, B_L)`, the purely inseparable case of Chow's theorem
  (`Hom.baseChangeMonoidHom_bijective_of_isPurelyInseparable`).
* For every extension `L / K`, every `f : A_L ⟶ B_L` is fixed by the automorphisms over some finite
  subextension (`exists_fixingSubgroup_le_stabilizer`). So `f` has finitely many conjugates
  (`finite_orbit_gal`). Since `Hom(A_L, B_L)` is finitely generated, the action on this lattice has
  an open kernel of finite index (`isOpen_ker_ofMulDistribMulAction_gal`,
  `finiteIndex_ker_ofMulDistribMulAction_gal`), and every automorphism acts with finite order
  (`isOfFinOrder_ofMulDistribMulAction_gal`).
* The sum of the conjugates of `f` is therefore defined over `K` when `L / K` is normal. It follows
  that if a homomorphism `g : C ⟶ B` over `K` factors through `i : C ⟶ A` over an algebraic
  extension, then a positive multiple of `g` factors through `i` over `K`
  (`exists_comp_eq_pow_of_baseChange_comp_eq`). The group law on homomorphisms is written
  multiplicatively.

The action of `σ` is the transport `AbelianVariety.homMapField` along `σ` (`homMapField_algEquiv`).

All names are in the namespace `TauCeti.AlgebraicGeometry.AbelianVariety`. The action is available
after `open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom`, like the group law.

## References

* W.-L. Chow, *Abelian varieties over function fields*, Trans. Amer. Math. Soc. 78 (1955),
  253–275.
* D. Mumford, *Abelian Varieties*, §19.
* A. Silverberg, *Fields of definition for homomorphisms of abelian varieties*, J. Pure Appl.
  Algebra 77 (1992), 253–262.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open TauCeti.AffineInvariantQuotient
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

noncomputable section

variable {K : Type u} [Field K] (A : AbelianVariety K) {B C : AbelianVariety K}
  {L : Type u} [Field L] [Algebra K L]

/-! ### The action -/

/-- The automorphism `id × Spec σ` of the scheme `A_L = A ×_K Spec L`, for an automorphism `σ` of
`L / K`. -/
def baseChangeGalois (σ : Gal(L/K)) :
    (A.baseChange L).toScheme ⟶ (A.baseChange L).toScheme :=
  (A.isPullback_baseChangeπ L).baseChangeSpecComap σ

/-- The automorphism `id × Spec σ` of `A_L` lies over `A`. -/
@[reassoc (attr := simp)]
theorem baseChangeGalois_comp_baseChangeπ (σ : Gal(L/K)) :
    A.baseChangeGalois σ ≫ A.baseChangeπ L = A.baseChangeπ L :=
  (A.isPullback_baseChangeπ L).baseChangeSpecComap_fst σ

/-- The automorphism `id × Spec σ` of `A_L` lies over `Spec σ`. -/
@[reassoc (attr := simp)]
theorem baseChangeGalois_comp_hom (σ : Gal(L/K)) :
    A.baseChangeGalois σ ≫ (A.baseChange L).toOver.hom =
      (A.baseChange L).toOver.hom ≫ specComap L Gal(L/K) σ :=
  (A.isPullback_baseChangeπ L).baseChangeSpecComap_snd σ

/-- The identity of `L` induces the identity of `A_L`. -/
@[simp]
theorem baseChangeGalois_one : A.baseChangeGalois (1 : Gal(L/K)) = 𝟙 _ :=
  (A.isPullback_baseChangeπ L).baseChangeSpecComap_one

/-- The automorphisms `id × Spec σ` form a right action on `A_L`. -/
theorem baseChangeGalois_mul (σ τ : Gal(L/K)) :
    A.baseChangeGalois (σ * τ) = A.baseChangeGalois σ ≫ A.baseChangeGalois τ :=
  (A.isPullback_baseChangeπ L).baseChangeSpecComap_mul σ τ

instance (σ : Gal(L/K)) : IsIso (A.baseChangeGalois σ) :=
  inferInstanceAs (IsIso ((A.isPullback_baseChangeπ L).baseChangeSpecComap σ))

/-- The automorphisms `id × Spec σ` move the zero section of `A_L` by `Spec σ`. -/
@[reassoc (attr := simp)]
theorem zeroSection_comp_baseChangeGalois (σ : Gal(L/K)) :
    (A.baseChange L).zeroSection ≫ A.baseChangeGalois σ =
      specComap L Gal(L/K) σ ≫ (A.baseChange L).zeroSection :=
  (A.isPullback_baseChangeπ L).hom_ext (by simp)
    (by simp [reassoc_of% (A.baseChange L).zeroSection_comp_toOver_hom])

variable {A}

variable (A) in
/-- The automorphism `baseChangeGalois`, as a morphism of schemes over `K`. -/
private def galoisOver (σ : Gal(L/K)) :
    (Over.map (Spec.algebraMap K L)).obj (A.baseChange L).toOver ⟶
      (Over.map (Spec.algebraMap K L)).obj (A.baseChange L).toOver :=
  Over.homMk (A.baseChangeGalois σ) (by simp)

/-- The morphism `A_L ⟶ B_L` which defines `σ • f` preserves the unit sections. -/
private theorem one_comp_symm_galoisOver_comp (σ : Gal(L/K))
    (f : A.baseChange L ⟶ B.baseChange L) :
    η[(A.baseChange L).toOver] ≫ (baseChangePointMulEquiv B L _).symm
        (galoisOver A σ ≫ compBaseChangeπMonoidHom _ _ f) = η[(B.baseChange L).toOver] := by
  refine Over.hom_ext_of_isPullback (B.isPullback_baseChangeπ L) ?_
  have h := baseChangePointMulEquiv_apply_left_eq_comp_baseChangeπ B L _
    ((baseChangePointMulEquiv B L _).symm (galoisOver A σ ≫ compBaseChangeπMonoidHom _ _ f))
  rw [MulEquiv.apply_symm_apply, Over.comp_left, compBaseChangeπMonoidHom_apply_left] at h
  rw [Over.comp_left, Category.assoc, ← h]
  -- The unit of an abelian variety and its zero section are the same morphism.
  exact (A.zeroSection_comp_baseChangeGalois_assoc σ _).trans (by simp)

/-- The conjugate of `f : A_L ⟶ B_L` by an automorphism `σ` of `L / K`; it is written `σ • f`. -/
private def galoisConj (σ : Gal(L/K)) (f : A.baseChange L ⟶ B.baseChange L) :
    A.baseChange L ⟶ B.baseChange L :=
  (Hom.equivPointed _ _).symm ⟨_, one_comp_symm_galoisOver_comp σ f⟩

/-- The morphism `A_L ⟶ B_L ⟶ B` of `σ • f` is that of `f` precomposed with `id × Spec σ`. -/
private theorem compBaseChangeπ_galoisConj (σ : Gal(L/K))
    (f : A.baseChange L ⟶ B.baseChange L) :
    compBaseChangeπMonoidHom _ _ (galoisConj σ f) =
      galoisOver A σ ≫ compBaseChangeπMonoidHom _ _ f := by
  rw [compBaseChangeπMonoidHom_apply, galoisConj, Hom.toOverHom_equivPointed_symm_apply,
    MulEquiv.apply_symm_apply]

namespace Hom

/-- The automorphisms of `L / K` act on the homomorphisms `A_L ⟶ B_L`: `σ • f` is `f` conjugated by
the automorphisms `id × Spec σ` of `A_L` and `B_L`
(`TauCeti.AlgebraicGeometry.AbelianVariety.baseChangeGalois_comp_toSchemeHom`). -/
@[no_expose] scoped instance instMulDistribMulAction :
    MulDistribMulAction Gal(L/K) (A.baseChange L ⟶ B.baseChange L) where
  -- Below, `σ • f` is `galoisConj σ f` by definition, so `compBaseChangeπ_galoisConj` applies.
  smul := galoisConj
  one_smul f := by
    apply compBaseChangeπMonoidHom_injective
    refine (compBaseChangeπ_galoisConj 1 f).trans ?_
    ext1
    simp [galoisOver]
  mul_smul σ τ f := by
    apply compBaseChangeπMonoidHom_injective
    refine (compBaseChangeπ_galoisConj _ f).trans (.trans ?_
      ((compBaseChangeπ_galoisConj σ _).trans
        (congrArg _ (compBaseChangeπ_galoisConj τ f))).symm)
    ext1
    simp [galoisOver, baseChangeGalois_mul]
  smul_mul σ f g := by
    apply compBaseChangeπMonoidHom_injective
    refine (compBaseChangeπ_galoisConj _ _).trans ?_
    rw [map_mul, map_mul, MonObj.comp_mul]
    exact congr_arg₂ (· * ·) (compBaseChangeπ_galoisConj σ f).symm
      (compBaseChangeπ_galoisConj σ g).symm
  smul_one σ := by
    apply compBaseChangeπMonoidHom_injective
    refine (compBaseChangeπ_galoisConj _ _).trans ?_
    rw [map_one, MonObj.comp_one]

end Hom

/-- The action of `σ` on `f : A_L ⟶ B_L` precomposes the morphism `A_L ⟶ B_L ⟶ B` with
`id × Spec σ`. This determines `σ • f`. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_smul_comp_baseChangeπ (σ : Gal(L/K)) (f : A.baseChange L ⟶ B.baseChange L) :
    Hom.toSchemeHom (σ • f) ≫ B.baseChangeπ L =
      A.baseChangeGalois σ ≫ Hom.toSchemeHom f ≫ B.baseChangeπ L := by
  have h := congrArg Over.Hom.left (compBaseChangeπ_galoisConj σ f)
  rw [Over.comp_left, compBaseChangeπMonoidHom_apply_left,
    compBaseChangeπMonoidHom_apply_left] at h
  -- `σ • f` is `galoisConj σ f`, and `galoisOver A σ` lifts `A.baseChangeGalois σ`, by definition.
  exact h

/-- The action is by conjugation with the automorphisms `id × Spec σ`. -/
@[reassoc]
theorem baseChangeGalois_comp_toSchemeHom (σ : Gal(L/K)) (f : A.baseChange L ⟶ B.baseChange L) :
    A.baseChangeGalois σ ≫ Hom.toSchemeHom f = Hom.toSchemeHom (σ • f) ≫ B.baseChangeGalois σ :=
  (B.isPullback_baseChangeπ L).hom_ext (by simp) (by simp)

/-- For an automorphism `σ` of `L / K`, the projection `A_L ⟶ A_L` attached to `σ` is
`id × Spec σ`. -/
@[simp]
theorem baseChangeMap_algEquiv (A : AbelianVariety K) (σ : Gal(L/K)) :
    A.baseChangeMap σ.toAlgHom = A.baseChangeGalois σ :=
  (A.isPullback_baseChangeπ L).hom_ext (by simp) (by simp [specComap_algEquiv])

/-- The transport of `f : A_L ⟶ B_L` along an automorphism `σ` of `L / K` is `σ • f`. -/
@[simp]
theorem homMapField_algEquiv (σ : Gal(L/K)) (f : A.baseChange L ⟶ B.baseChange L) :
    homMapField σ.toAlgHom f = σ • f :=
  Hom.ext_of_comp_baseChangeπ (by simp)

/-- Automorphisms of `L / K` fix the homomorphisms defined over `K`. -/
@[simp]
theorem smul_baseChange (σ : Gal(L/K)) (f : A ⟶ B) :
    σ • Hom.baseChange f L = Hom.baseChange f L := by
  apply Hom.ext_of_comp_baseChangeπ
  rw [toSchemeHom_smul_comp_baseChangeπ, (isPullback_toSchemeHom_baseChange f L).w,
    baseChangeGalois_comp_baseChangeπ_assoc]

/-- Automorphisms of `L / K` fix the identity. -/
@[simp]
theorem smul_id (σ : Gal(L/K)) : σ • 𝟙 (A.baseChange L) = 𝟙 _ := by
  rw [← Hom.baseChange_id, smul_baseChange]

/-- Automorphisms of `L / K` fix multiplication by `n`. -/
@[simp]
theorem smul_mulBy (σ : Gal(L/K)) (n : ℤ) :
    σ • mulBy (A.baseChange L) n = mulBy (A.baseChange L) n := by
  rw [← baseChange_mulBy, smul_baseChange]

/-- The action is compatible with composition. -/
@[simp]
theorem smul_comp (σ : Gal(L/K)) (f : A.baseChange L ⟶ B.baseChange L)
    (g : B.baseChange L ⟶ C.baseChange L) : σ • (f ≫ g) = (σ • f) ≫ (σ • g) := by
  apply Hom.ext_of_comp_baseChangeπ
  simp [← baseChangeGalois_comp_toSchemeHom_assoc]

/-! ### Descent -/

/-- **Homomorphisms descend along a normal extension.** For a normal extension `L / K`, possibly
infinite or inseparable, a homomorphism `A_L ⟶ B_L` is defined over `K` if and only if it is fixed
by the automorphisms of `L / K`. -/
theorem exists_hom_baseChange_eq_iff [Normal K L] {f : A.baseChange L ⟶ B.baseChange L} :
    (∃ g : A ⟶ B, Hom.baseChange g L = f) ↔ ∀ σ : Gal(L/K), σ • f = f := by
  refine ⟨by rintro ⟨g, rfl⟩ σ; exact smul_baseChange σ g, fun hf ↦ ?_⟩
  have : IsIso A.toOver.hom.appTop :=
    A.toOver.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  have h₀ : (A.baseChange L).zeroSection ≫ Hom.toSchemeHom f ≫ B.baseChangeπ L =
      Spec.algebraMap K L ≫ η[B.toOver].left := by
    simp
  obtain ⟨g, hg, -⟩ := (A.isPullback_baseChangeπ L).existsUnique_comp_left_eq_of_normal
    A.baseChangeGalois_comp_baseChangeπ A.baseChangeGalois_comp_hom
    (Hom.toSchemeHom f ≫ B.baseChangeπ L)
    (fun σ ↦ by rw [← toSchemeHom_smul_comp_baseChangeπ, hf]) η[A.toOver] η[B.toOver]
    (A.baseChange L).zeroSection (A.zeroSection_comp_baseChangeπ L) h₀
  have hg₀ : η[A.toOver] ≫ g = η[B.toOver] :=
    comp_eq_of_comp_left_eq (A.zeroSection_comp_baseChangeπ L) h₀ hg
  refine ⟨(Hom.equivPointed A B).symm ⟨g, hg₀⟩, Hom.ext_of_comp_baseChangeπ ?_⟩
  rw [(isPullback_toSchemeHom_baseChange _ L).w, ← hg]
  exact congrArg (fun k ↦ A.baseChangeπ L ≫ k.left) (Hom.toOverHom_equivPointed_symm_apply ⟨g, hg₀⟩)

variable (A B L) in
/-- For a normal extension `L / K`, extension of scalars identifies `Hom(A, B)` with the subgroup of
`Hom(A_L, B_L)` fixed by the automorphisms of `L / K`. -/
def baseChangeEquivFixedPoints [Normal K L] :
    (A ⟶ B) ≃* FixedPoints.subgroup Gal(L/K) (A.baseChange L ⟶ B.baseChange L) :=
  .ofBijective ((Hom.baseChangeMonoidHom A B L).codRestrict
      (FixedPoints.subgroup Gal(L/K) (A.baseChange L ⟶ B.baseChange L)) fun f σ ↦ by simp)
    ⟨(MonoidHom.injective_codRestrict _ _ _).mpr (Hom.baseChangeMonoidHom_injective A B L),
      fun f ↦ (exists_hom_baseChange_eq_iff.mpr f.property).imp fun g h ↦
        Subtype.ext ((Hom.baseChangeMonoidHom_apply g L).trans h)⟩

/-- The identification of `Hom(A, B)` with the fixed points of `Hom(A_L, B_L)` is extension of
scalars. -/
@[simp]
theorem coe_baseChangeEquivFixedPoints_apply [Normal K L] (f : A ⟶ B) :
    (baseChangeEquivFixedPoints A B L f : A.baseChange L ⟶ B.baseChange L) = Hom.baseChange f L :=
  -- The equivalence is a codomain restriction of `Hom.baseChangeMonoidHom`, by definition.
  Hom.baseChangeMonoidHom_apply f L

/-- The homomorphism `A ⟶ B` corresponding to a fixed point `f` of `Hom(A_L, B_L)` base changes to
`f`. -/
@[simp]
theorem baseChange_baseChangeEquivFixedPoints_symm [Normal K L]
    (f : FixedPoints.subgroup Gal(L/K) (A.baseChange L ⟶ B.baseChange L)) :
    Hom.baseChange ((baseChangeEquivFixedPoints A B L).symm f) L = f := by
  rw [← coe_baseChangeEquivFixedPoints_apply, MulEquiv.apply_symm_apply]

variable (A B L) in
/-- **Chow's theorem**, purely inseparable case. For a purely inseparable extension `L / K`, every
homomorphism `A_L ⟶ B_L` is defined over `K`. -/
theorem Hom.baseChangeMonoidHom_bijective_of_isPurelyInseparable [IsPurelyInseparable K L] :
    Function.Bijective (Hom.baseChangeMonoidHom A B L) := by
  refine ⟨Hom.baseChangeMonoidHom_injective A B L, fun f ↦ ?_⟩
  simp_rw [Hom.baseChangeMonoidHom_apply]
  refine exists_hom_baseChange_eq_iff.mpr fun σ ↦ ?_
  rw [show σ = 1 from AlgEquiv.coe_toAlgHom_injective (Subsingleton.elim _ _), one_smul]

variable (L) in
/-- Extension of scalars to a purely inseparable extension is full on abelian varieties. -/
instance full_baseChangeFunctor_of_isPurelyInseparable [IsPurelyInseparable K L] :
    (baseChangeFunctor (K := K) L).Full where
  map_surjective {A B} f := by
    obtain ⟨g, hg⟩ := (Hom.baseChangeMonoidHom_bijective_of_isPurelyInseparable A B L).2
      (eqToHom (baseChangeFunctor_obj L A).symm ≫ f ≫ eqToHom (baseChangeFunctor_obj L B))
    rw [Hom.baseChangeMonoidHom_apply] at hg
    exact ⟨g, by simp [hg]⟩

/-! ### Finite level -/

/-- Every homomorphism `f : A_L ⟶ B_L` is fixed by the automorphisms of `L` over some finite
subextension `F` of `L / K`: `Hom(A_L, B_L)` is a discrete module under the automorphisms of
`L / K`. The extension `L / K` is arbitrary. -/
theorem exists_fixingSubgroup_le_stabilizer (f : A.baseChange L ⟶ B.baseChange L) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      F.fixingSubgroup ≤ MulAction.stabilizer Gal(L/K) f := by
  obtain ⟨F, hF, h⟩ := exists_finiteDimensional_forall_homMapField_eq f
  refine ⟨F, hF, fun σ hσ ↦ ?_⟩
  rw [MulAction.mem_stabilizer_iff, ← homMapField_algEquiv,
    h L σ.toAlgHom (AlgHom.id K L) fun x hx ↦ hσ ⟨x, hx⟩, homMapField_algHom_id]

/-- A homomorphism `A_L ⟶ B_L` has finitely many conjugates under the automorphisms of `L / K`. -/
theorem finite_orbit_gal (f : A.baseChange L ⟶ B.baseChange L) :
    (MulAction.orbit Gal(L/K) f).Finite := by
  obtain ⟨F, hF, hf⟩ := exists_fixingSubgroup_le_stabilizer f
  exact (MulAction.finite_orbit_iff_finiteIndex_stabilizer f).mpr (Subgroup.finiteIndex_of_le hf)

/-- The automorphisms fixing a suitable finite extension of `K` in `L` act trivially on
`Hom(A_L, B_L)`, since they fix a finite set of generators. -/
private theorem exists_fixingSubgroup_le_ker :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ F.fixingSubgroup ≤
      (Representation.ofMulDistribMulAction Gal(L/K) (A.baseChange L ⟶ B.baseChange L)).ker := by
  choose F hF h using fun f : A.baseChange L ⟶ B.baseChange L ↦
    exists_fixingSubgroup_le_stabilizer f
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := Additive (A.baseChange L ⟶ B.baseChange L))
  refine ⟨⨆ f : s, F f.val.toMul, inferInstance, fun σ hσ ↦ ?_⟩
  rw [MonoidHom.mem_ker]
  refine LinearMap.ext_on hs fun f hf ↦ ?_
  exact congrArg Additive.ofMul <| h f.toMul <|
    IntermediateField.fixingSubgroup_antitone (le_iSup (fun f : s ↦ F f.val.toMul) ⟨f, hf⟩) hσ

/-- **The action of `Gal(L/K)` on the lattice `Hom(A_L, B_L)` is continuous**: its kernel is open
for the Krull topology. The extension `L / K` is arbitrary. -/
theorem isOpen_ker_ofMulDistribMulAction_gal :
    IsOpen ((Representation.ofMulDistribMulAction Gal(L/K)
      (A.baseChange L ⟶ B.baseChange L)).ker : Set Gal(L/K)) := by
  obtain ⟨F, _, hF⟩ := exists_fixingSubgroup_le_ker (A := A) (B := B) (L := L)
  exact Subgroup.isOpen_mono hF F.fixingSubgroup_isOpen

/-- **The action of `Gal(L/K)` on `Hom(A_L, B_L)` factors through a finite group**: its kernel has
finite index. -/
instance finiteIndex_ker_ofMulDistribMulAction_gal :
    (Representation.ofMulDistribMulAction Gal(L/K)
      (A.baseChange L ⟶ B.baseChange L)).ker.FiniteIndex := by
  obtain ⟨F, _, hF⟩ := exists_fixingSubgroup_le_ker (A := A) (B := B) (L := L)
  exact Subgroup.finiteIndex_of_le hF

/-- Every automorphism of `L` over `K` acts on `Hom(A_L, B_L)` with finite order, even if it has
infinite order itself. -/
theorem isOfFinOrder_ofMulDistribMulAction_gal (σ : Gal(L/K)) :
    IsOfFinOrder (Representation.ofMulDistribMulAction Gal(L/K)
      (A.baseChange L ⟶ B.baseChange L) σ) :=
  MonoidHom.isOfFinOrder_of_finite_range _ (MonoidHom.finite_range_of_le_ker _ le_rfl) σ

/-- The case of a normal extension of `exists_comp_eq_pow_of_baseChange_comp_eq`. -/
private theorem exists_comp_eq_pow_of_baseChange_comp_eq_of_normal [Normal K L]
    {i : C ⟶ A} {g : C ⟶ B} {r : A.baseChange L ⟶ B.baseChange L}
    (hr : Hom.baseChange i L ≫ r = Hom.baseChange g L) :
    ∃ (r₀ : A ⟶ B) (n : ℕ), n ≠ 0 ∧ i ≫ r₀ = g ^ n := by
  have := (finite_orbit_gal r).fintype
  -- The product of the conjugates of `r` is fixed by the automorphisms of `L / K`.
  obtain ⟨r₀, hr₀⟩ := (exists_hom_baseChange_eq_iff
      (f := ∏ t : MulAction.orbit Gal(L/K) r, (t : A.baseChange L ⟶ B.baseChange L))).mpr fun σ ↦ by
    rw [Finset.smul_prod']
    exact Equiv.prod_comp (MulAction.toPerm σ : Equiv.Perm (MulAction.orbit Gal(L/K) r))
      fun t ↦ (t : A.baseChange L ⟶ B.baseChange L)
  have : Nonempty (MulAction.orbit Gal(L/K) r) := ⟨r, MulAction.mem_orbit_self r⟩
  refine ⟨r₀, Fintype.card (MulAction.orbit Gal(L/K) r), Fintype.card_ne_zero,
    Hom.baseChangeMonoidHom_injective C B L ?_⟩
  -- Every conjugate `t` of `r` satisfies `i ≫ t = g` over `L`, as `i` and `g` are fixed.
  have ht (t : MulAction.orbit Gal(L/K) r) : Hom.baseChange i L ≫ t.val = Hom.baseChange g L := by
    obtain ⟨_, σ, rfl⟩ := t
    simpa using congrArg (σ • ·) hr
  simp [map_pow, hr₀, ht]

/-- Let `L / K` be an algebraic extension, and `i : C ⟶ A` and `g : C ⟶ B` homomorphisms over `K`.
If `g` factors through `i` over `L`, then a positive multiple of `g`, in this multiplicative
notation a power `g ^ n` with `n ≠ 0`, factors through `i` over `K`. -/
theorem exists_comp_eq_pow_of_baseChange_comp_eq [Algebra.IsAlgebraic K L] {i : C ⟶ A} {g : C ⟶ B}
    {r : A.baseChange L ⟶ B.baseChange L} (hr : Hom.baseChange i L ≫ r = Hom.baseChange g L) :
    ∃ (r₀ : A ⟶ B) (n : ℕ), n ≠ 0 ∧ i ≫ r₀ = g ^ n := by
  -- Pass to the algebraic closure of `L`, which is normal over `K`.
  let M := AlgebraicClosure L
  have hrM : Hom.baseChange (Hom.baseChange i L) M ≫ Hom.baseChange r M =
      Hom.baseChange (Hom.baseChange g L) M := by
    rw [← Hom.baseChange_comp, hr]
  refine exists_comp_eq_pow_of_baseChange_comp_eq_of_normal (L := M)
    (r := (A.baseChangeTowerIso L M).inv ≫ Hom.baseChange r M ≫ (B.baseChangeTowerIso L M).hom) ?_
  rw [← cancel_epi (C.baseChangeTowerIso L M).hom]
  simp [← baseChangeTowerIso_hom_naturality_assoc, ← baseChangeTowerIso_hom_naturality,
    reassoc_of% hrM]

end

end TauCeti.AlgebraicGeometry.AbelianVariety
