/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
public import TauCeti.NumberTheory.LocalField.Unramified.WeilAction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.TwistedConjClasses

import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.DiagonalizableGroup
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Hilbert90
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange

/-!
# Kottwitz's set and the cohomology of the Weil group

Let `E` be a nonarchimedean local field, `L = Breve E` the completion of its maximal unramified
extension with Frobenius `σ`, and `G = Spec H` an affine group over `E`. The Weil group `W_E` acts
on the separable closure `Lˢ` of `L`, see `TauCeti.MaxUnramifiedCompletion.weilAction`, and hence on
the discrete group `G(Lˢ)`. The points of `G(Lˢ)` fixed by inertia are those of `G(L)`, on which an
element of `W_E` acts as the power of `σ` given by its degree.

This file constructs the canonical map from Kottwitz's set `B(G)` to `H¹(W_E, G(Lˢ))`. The class of
`b ∈ G(L)` goes to the class of the cocycle that is trivial on inertia and has the value `b` at each
element of degree `1`. The map is injective for each `G`, and its image consists of the classes with
trivial restriction to inertia. Inertia acts on `Lˢ` as the absolute Galois group of `L`, so the map
is bijective if `H¹(L, G)` is trivial. This is the case for `GL_n`, for `SL_n` and for split tori,
by Hilbert 90. For `G` commutative the map is a group homomorphism.

Bijectivity fails in general. For instance, a ramified quadratic character of `W_E` is a class with
values in the constant group `ℤ/2` that is not trivial on inertia.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.breveInclusion`: the inclusion of `G(L)` into `G(Lˢ)`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1`: the map `B(G) → H¹(W_E, G(Lˢ))`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1Hom`: this map as a homomorphism, for
  commutative `G`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.mem_range_breveInclusion_iff`: the points of `G(Lˢ)` fixed by
  inertia are those of `G(L)`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_mk`: the value of the map on the class of
  `b`, in terms of any cocycle that is trivial on inertia.
* `TauCeti.MaxUnramifiedCompletion.map_kottwitzSetToWeilH1`: naturality in `G`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_injective`: the map is injective.
* `TauCeti.MaxUnramifiedCompletion.mem_range_kottwitzSetToWeilH1_iff`: its image consists of the
  classes with trivial restriction to inertia.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_bijective`: the map is bijective if
  `H¹(L, G)` is trivial.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_generalLinear_bijective`,
  `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_specialLinear_bijective` and
  `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_monoidAlgebra_bijective`: the map is
  bijective for `GL_n`, for `SL_n` and for split tori.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 1.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014).
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section III.2.
-/

public section

open AlgHom TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

open ClassFieldTheory

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*} [Semiring H] [HopfAlgebra E H]

/-! ### The Weil group action on points -/

/-- **The action of the Weil group on `G(Lˢ)`**, through its action `weilAction` on the separable
closure `Lˢ` of `L = Breve E`. -/
noncomputable instance :
    MulDistribMulAction (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E))) :=
  .compHom _ (weilAction E)

/-- The Weil group acts on points through `weilAction`. -/
theorem weilGroup_smul_galoisPoints_def (w : WeilGroup E)
    (x : GaloisPoints E H (SeparableClosure (Breve E))) : w • x = weilAction E w • x :=
  (rfl)

/-- For an affine group `G` of finite type, the action on the discrete group `G(Lˢ)` is continuous,
because a point is determined by its values at finitely many functions. -/
instance [Algebra.FiniteType E H] :
    ContinuousSMul (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E))) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ ?_
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := E) (A := H)
  let φ := ((GaloisPoints.equiv E H (SeparableClosure (Breve E))).symm x).ofConv
  convert isOpen_biInter_finset (s := s) fun a _ ↦ isOpen_setOf_weilAction_eq_self (φ a) using 1
  ext w
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, weilGroup_smul_galoisPoints_def,
    GaloisPoints.smul_eq_self_iff]
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h a _ ↦ (AlgEquiv.smul_algHom_apply _ φ a).symm.trans (DFunLike.congr_fun h a),
    fun h ↦ AlgHom.ext_of_adjoin_eq_top hs fun a ha ↦
      (AlgEquiv.smul_algHom_apply _ φ a).trans (h a ha)⟩

/-! ### The map from `B(G)` -/

variable (E H) in
/-- The inclusion of `G(Breve E)` into `G(Lˢ)`. -/
noncomputable def breveInclusion :
    WithConv (H →ₐ[E] Breve E) →* GaloisPoints E H (SeparableClosure (Breve E)) :=
  (GaloisPoints.equiv E H _).toMonoidHom.comp
    (mapValue (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E))))

/-- The point of `G(Lˢ)` underlying `breveInclusion E H b` is `b` followed by `Breve E → Lˢ`. -/
@[simp]
theorem equiv_symm_breveInclusion (b : WithConv (H →ₐ[E] Breve E)) :
    (GaloisPoints.equiv E H _).symm (breveInclusion E H b) =
      mapValue (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E))) b :=
  (GaloisPoints.equiv E H _).symm_apply_apply _

variable (E H) in
/-- The inclusion of `G(Breve E)` into `G(Lˢ)` is injective. -/
theorem breveInclusion_injective : Function.Injective (breveInclusion E H) :=
  (GaloisPoints.equiv E H _).injective.comp
    (mapValue_injective (algebraMap (Breve E) (SeparableClosure (Breve E))).injective)

/-- An element of the Weil group acts on `G(Breve E)` as the power of Frobenius given by its
degree. -/
theorem smul_breveInclusion (w : WeilGroup E) (b : WithConv (H →ₐ[E] Breve E)) :
    w • breveInclusion E H b =
      breveInclusion E H (mapValue (frobenius E ^ (weilDegree E w).toAdd).toAlgHom b) := by
  refine GaloisPoints.ext fun a ↦ ?_
  rw [weilGroup_smul_galoisPoints_def, GaloisPoints.equiv_symm_smul_apply,
    equiv_symm_breveInclusion, equiv_symm_breveInclusion, mapValue_apply, mapValue_apply,
    mapValue_apply]
  exact weilAction_algebraMap w (b.ofConv a)

/-- **The points of `G(Lˢ)` fixed by inertia** are the points of `G(Breve E)`. -/
theorem mem_range_breveInclusion_iff {x : GaloisPoints E H (SeparableClosure (Breve E))} :
    x ∈ Set.range (breveInclusion E H) ↔ ∀ w, weilDegree E w = 1 → w • x = x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨b, rfl⟩ w hw
    rw [smul_breveInclusion, hw, toAdd_one, zpow_zero]
    exact congrArg (breveInclusion E H) (DFunLike.congr_fun mapValue_id b)
  · obtain ⟨b, hb⟩ : (GaloisPoints.equiv E H _).symm x ∈ MonoidHom.mrange (mapValue (H := H)
        (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E)))) :=
      (mem_mrange_mapValue_iff (algebraMap (Breve E) (SeparableClosure (Breve E))).injective).2
        fun a ↦ forall_weilAction_eq_self_iff.1 fun w hw ↦ by
          rw [← GaloisPoints.equiv_symm_smul_apply, ← weilGroup_smul_galoisPoints_def, h w hw]
    exact ⟨b, (congrArg (GaloisPoints.equiv E H _) hb).trans (MulEquiv.apply_symm_apply _ x)⟩

/-- The inclusion of `G(Breve E)` into `G(Lˢ)` is natural in `G`. -/
theorem map_breveInclusion {H' : Type*} [Semiring H'] [HopfAlgebra E H'] (φ : H →ₐc[E] H')
    (b : WithConv (H' →ₐ[E] Breve E)) :
    GaloisPoints.map _ φ (breveInclusion E H' b) =
      breveInclusion E H (BialgHom.mapDomain φ b) :=
  (GaloisPoints.map_equiv φ _).trans
    (congrArg (GaloisPoints.equiv E H _) (BialgHom.mapDomain_mapValue_apply φ _ b))

variable (E) in
/-- The degree of the Weil group as a continuous homomorphism. -/
private noncomputable abbrev weilDegreeHom : WeilGroup E →ₜ* Multiplicative ℤ :=
  ⟨weilDegree E, continuous_weilDegree E⟩

variable (E H) in
/-- Frobenius on `G(Breve E)` is the action of each element of degree `1`. -/
private theorem breveInclusion_frobenius {w : WeilGroup E} (hw : weilDegree E w = .ofAdd 1)
    (b : WithConv (H →ₐ[E] Breve E)) :
    breveInclusion E H (mapValue (frobenius E : Breve E →ₐ[E] Breve E) b) =
      w • breveInclusion E H b := by
  rw [smul_breveInclusion, hw, toAdd_ofAdd, zpow_one]

variable (E H) in
/-- Inertia acts trivially on `G(Breve E)`. -/
private theorem smul_breveInclusion_of_eq_one (w : WeilGroup E) (hw : weilDegree E w = 1)
    (b : WithConv (H →ₐ[E] Breve E)) : w • breveInclusion E H b = breveInclusion E H b :=
  mem_range_breveInclusion_iff.1 ⟨b, rfl⟩ w hw

variable (E) in
/-- The Weil group has elements of degree `1`, the arithmetic Frobenius lifts. -/
private theorem exists_weilDegreeHom_eq : ∃ w, weilDegreeHom E w = .ofAdd 1 :=
  surjective_weilDegree E (.ofAdd 1)

variable (E H) in
/-- **The map from Kottwitz's set `B(G)` to the cohomology `H¹(W_E, G(Lˢ))` of the Weil group.** The
class of `b` goes to the class of the cocycle that is trivial on inertia and has the value `b` at
each element of degree `1`, see `kottwitzSetToWeilH1_mk`. -/
noncomputable def kottwitzSetToWeilH1 : KottwitzSet E H →
    NonabelianH1 (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E))) :=
  NonabelianH1.ofTwistedConjClasses (exists_weilDegreeHom_eq E).choose_spec
    (breveInclusion_frobenius E H (exists_weilDegreeHom_eq E).choose_spec)
    (smul_breveInclusion_of_eq_one E H)

/-- If a cocycle `c` is trivial on inertia and has the value `b` at some element of degree `1`, then
the class of `b` goes to the class of `c`. -/
theorem kottwitzSetToWeilH1_mk {b : WithConv (H →ₐ[E] Breve E)} {w : WeilGroup E}
    (hw : weilDegree E w = .ofAdd 1)
    {c : NonabelianH1.Cocycle (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E)))}
    (hc : ∀ v, weilDegree E v = 1 → c v = 1) (hcw : c w = breveInclusion E H b) :
    kottwitzSetToWeilH1 E H (.mk _ b) = .mk c := by
  have h₀ := (exists_weilDegreeHom_eq E).choose_spec
  have hb (v) (hv : weilDegree E v = 1) := smul_breveInclusion_of_eq_one E H v hv b
  rw [kottwitzSetToWeilH1]
  refine (NonabelianH1.ofTwistedConjClasses_mk _ _ _ b).trans (congrArg NonabelianH1.mk ?_)
  -- A cocycle that is trivial on inertia has the same value at all elements of degree `1`.
  exact NonabelianH1.Cocycle.ext_of_degree (deg := weilDegreeHom E) hw
    (fun v hv ↦ (NonabelianH1.Cocycle.ofDegree_apply_of_eq_one h₀ hb hv).trans (hc v hv).symm)
    ((NonabelianH1.Cocycle.ofDegree_apply_of_eq_ofAdd_one h₀ hb hw).trans hcw.symm)

variable (E H) in
/-- The class of `1` goes to the base point. -/
@[simp]
theorem kottwitzSetToWeilH1_one :
    kottwitzSetToWeilH1 E H (.mk _ (1 : WithConv (H →ₐ[E] Breve E))) = 1 := by
  rw [kottwitzSetToWeilH1]
  exact NonabelianH1.ofTwistedConjClasses_one _ _ _

/-- **Naturality in `G`** of the map `B(G) → H¹(W_E, G(Lˢ))`. -/
theorem map_kottwitzSetToWeilH1 {H' : Type*} [Semiring H'] [HopfAlgebra E H'] (φ : H →ₐc[E] H')
    (x : KottwitzSet E H') :
    NonabelianH1.map (.id _) (GaloisPoints.map _ φ)
        (fun w x ↦ GaloisPoints.map_smul φ (weilAction E w) x) (kottwitzSetToWeilH1 E H' x) =
      kottwitzSetToWeilH1 E H
        (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E) φ x) := by
  rw [AlgHom.TwistedConjClasses.mapDomain_eq_map, kottwitzSetToWeilH1, kottwitzSetToWeilH1]
  exact NonabelianH1.map_ofTwistedConjClasses _ _ _ _ _ _ (.id _) (fun _ ↦ rfl)
    (GaloisPoints.map _ φ) _ _ _ (fun b ↦ (map_breveInclusion φ b).symm) x

variable (E H) in
/-- **`B(G) → H¹(W_E, G(Lˢ))` is injective.** -/
theorem kottwitzSetToWeilH1_injective : Function.Injective (kottwitzSetToWeilH1 E H) := by
  rw [kottwitzSetToWeilH1]
  exact NonabelianH1.ofTwistedConjClasses_injective _ _ _ (breveInclusion_injective E H)
    fun _ h ↦ mem_range_breveInclusion_iff.2 h

/-- **The image of `B(G)` in `H¹(W_E, G(Lˢ))`** consists of the classes with trivial restriction to
inertia, the kernel of the degree. -/
theorem mem_range_kottwitzSetToWeilH1_iff
    {x : NonabelianH1 (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E)))} :
    x ∈ Set.range (kottwitzSetToWeilH1 E H) ↔ NonabelianH1.res (weilDegree E).ker x = 1 := by
  rw [kottwitzSetToWeilH1]
  exact NonabelianH1.mem_range_ofTwistedConjClasses_iff _ _ _
    fun _ h ↦ (mem_range_breveInclusion_iff (E := E) (H := H)).2 h

/-- If `H¹(Breve E, G)` is trivial, then so is `H¹` of inertia with values in `G(Lˢ)`. -/
theorem subsingleton_nonabelianH1_ker_weilDegree
    [Subsingleton (GaloisH1 (Breve E) (Breve E ⊗[E] H))] :
    Subsingleton (NonabelianH1 (weilDegree E).ker
      (GaloisPoints E H (SeparableClosure (Breve E)))) := by
  let ψ : AbsoluteGaloisGroup (Breve E) →ₜ* (weilDegree E).ker :=
    ⟨((inertiaToWeil E).comp (absoluteGaloisGroupBreveEquiv E).toMonoidHom).codRestrict _
      fun g ↦ weilDegree_inertiaToWeil _,
      ((isOpenEmbedding_inertiaToWeil E).continuous.comp
        (absoluteGaloisGroupBreveEquiv E).continuous).subtype_mk _⟩
  have hψ : Function.Surjective ψ := fun ⟨w, hw⟩ ↦ by
    have hw' : w ∈ (inertiaToWeil E).range := by rwa [range_inertiaToWeil, ← ker_weilDegree]
    obtain ⟨v, rfl⟩ := hw'
    obtain ⟨g, rfl⟩ := (absoluteGaloisGroupBreveEquiv E).surjective v
    exact ⟨g, rfl⟩
  refine (NonabelianH1.map_injective_of_surjective_of_bijective (ψ := ψ)
    (φ := GaloisPoints.baseChange (Breve E) H (.id E (SeparableClosure (Breve E))))
    (fun g x ↦ ?_) hψ (GaloisPoints.baseChange_id_bijective (Breve E) H)).subsingleton
  refine GaloisPoints.baseChange_smul (Breve E)
    (σ := weilAction E (inertiaToWeil E (absoluteGaloisGroupBreveEquiv E g))) (fun y ↦ ?_) x
  simp [weilAction_inertiaToWeil]

variable (E H) in
/-- **`B(G) = H¹(W_E, G(Lˢ))`** if the Galois cohomology `H¹(Breve E, G)` is trivial. -/
theorem kottwitzSetToWeilH1_bijective [Subsingleton (GaloisH1 (Breve E) (Breve E ⊗[E] H))] :
    Function.Bijective (kottwitzSetToWeilH1 E H) :=
  have := subsingleton_nonabelianH1_ker_weilDegree (E := E) (H := H)
  ⟨kottwitzSetToWeilH1_injective E H, fun _ ↦
    (mem_range_kottwitzSetToWeilH1_iff (E := E) (H := H)).2 (Subsingleton.elim _ _)⟩

/-! ### Commutative groups -/

section IsCocomm

section Ring

/- This section restates the general results for the points of a commutative affine group over an
arbitrary commutative ring `B`. Over `Breve E` itself, unification does not identify the several
paths to the ring structure. -/

variable {R B H Γ A : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [Semiring H]
  [HopfAlgebra R H] [Coalgebra.IsCocomm R H] [Group Γ] [TopologicalSpace Γ] [CommGroup A]
  [TopologicalSpace A] [IsTopologicalGroup A] [MulDistribMulAction Γ A]
  {deg : Γ →ₜ* Multiplicative ℤ} {φ : Γ} (hφ : deg φ = .ofAdd 1) {σ : B →ₐ[R] B}
  {j : WithConv (H →ₐ[R] B) →* A} (hj : ∀ b, j (mapValue σ b) = φ • j b)
  (hker : ∀ γ, deg γ = 1 → ∀ b, γ • j b = j b)

/-- The homomorphism `NonabelianH1.ofTwistedConjClassesHom` for groups of points. -/
private noncomputable def pointsHom : σ.TwistedConjClasses H →* NonabelianH1 Γ A :=
  NonabelianH1.ofTwistedConjClassesHom hφ hj hker

private theorem pointsHom_apply (x : σ.TwistedConjClasses H) :
    pointsHom hφ hj hker x = NonabelianH1.ofTwistedConjClasses hφ hj hker x :=
  NonabelianH1.ofTwistedConjClassesHom_apply hφ hj hker x

end Ring

variable [Coalgebra.IsCocomm E H]

variable (E H) in
/-- For a commutative affine group `G`, for instance a torus, the map `B(G) → H¹(W_E, G(Lˢ))` as a
group homomorphism. -/
noncomputable def kottwitzSetToWeilH1Hom : KottwitzSet E H →*
    NonabelianH1 (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E))) :=
  pointsHom (exists_weilDegreeHom_eq E).choose_spec
    (breveInclusion_frobenius E H (exists_weilDegreeHom_eq E).choose_spec)
    (smul_breveInclusion_of_eq_one E H)

/-- The homomorphism has the same values as `kottwitzSetToWeilH1`. -/
@[simp]
theorem kottwitzSetToWeilH1Hom_apply (x : KottwitzSet E H) :
    kottwitzSetToWeilH1Hom E H x = kottwitzSetToWeilH1 E H x := by
  rw [kottwitzSetToWeilH1Hom, kottwitzSetToWeilH1]
  exact pointsHom_apply _ _ _ x

end IsCocomm

/-! ### General linear groups, special linear groups and split tori -/

variable (E) in
/-- **`B(GL_n) = H¹(W_E, GL_n(Lˢ))`**, by Hilbert 90 over `Breve E`. -/
theorem kottwitzSetToWeilH1_generalLinear_bijective (n : ℕ) :
    Function.Bijective (kottwitzSetToWeilH1 E (GeneralLinear.coordinateHopfAlgebra E n)) :=
  have : Subsingleton
      (GaloisH1 (Breve E) (Breve E ⊗[E] GeneralLinear.coordinateHopfAlgebra E n)) :=
    (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv E
      (Breve E) n).subsingleton_nonabelianH1_galoisPoints
  kottwitzSetToWeilH1_bijective E _

variable (E) in
/-- **`B(SL_n) = H¹(W_E, SL_n(Lˢ))`**, by Hilbert 90 over `Breve E`. -/
theorem kottwitzSetToWeilH1_specialLinear_bijective (n : ℕ) :
    Function.Bijective (kottwitzSetToWeilH1 E (SpecialLinear.coordinateHopfAlgebra E n)) :=
  have : Subsingleton
      (GaloisH1 (Breve E) (Breve E ⊗[E] SpecialLinear.coordinateHopfAlgebra E n)) :=
    (CommHopfAlgCat.ofIso (SpecialLinear.coordinateHopfAlgebraBaseChangeIso.{u, u} E
      (Breve E) n)).subsingleton_nonabelianH1_galoisPoints
  kottwitzSetToWeilH1_bijective E _

variable (E) in
/-- **`B(T) = H¹(W_E, T(Lˢ))` for a split torus** `T = Spec E[M]`, where `M` is a free abelian
group. The rank may be infinite. -/
theorem kottwitzSetToWeilH1_monoidAlgebra_bijective (M : Type*) [CommGroup M]
    [Module.Free ℤ (Additive M)] :
    Function.Bijective (kottwitzSetToWeilH1 E (MonoidAlgebra E M)) :=
  have : Subsingleton (GaloisH1 (Breve E) (Breve E ⊗[E] MonoidAlgebra E M)) :=
    (MonoidAlgebra.scalarTensorBialgEquiv E (Breve E)
      (G := M)).subsingleton_nonabelianH1_galoisPoints
  kottwitzSetToWeilH1_bijective E _

end TauCeti.MaxUnramifiedCompletion
