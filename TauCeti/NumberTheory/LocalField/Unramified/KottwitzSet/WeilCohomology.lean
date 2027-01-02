/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Completion.WeilAction.Points
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.TwistedConjClasses

import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.DiagonalizableGroup
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Hilbert90
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.GaloisCohomology
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Inflation

/-!
# Kottwitz's set and the cohomology of the Weil group

Let `E` be a nonarchimedean local field, `L = Breve E` the completion of its maximal unramified
extension with Frobenius `σ`, and `G = Spec H` an affine group over `E`. The Weil group `W_E` acts
on the group `G(Lˢ)` of points over the separable closure `Lˢ` of `L`, see
`TauCeti.NumberTheory.LocalField.Unramified.Completion.WeilAction.Points`. The points of `G(Lˢ)`
fixed by inertia are those of `G(L)`, on which an element of `W_E` acts as the power of `σ` given by
its degree.

This file constructs the canonical map from Kottwitz's set `B(G)` to `H¹(W_E, G(Lˢ))`. The class of
`b ∈ G(L)` goes to the class of the cocycle that is trivial on inertia and has the value `b` at each
element of degree `1`. The map is injective for each `G`, and its image consists of the classes with
trivial restriction to inertia. Inertia acts on `Lˢ` as the absolute Galois group of `L`, so the map
is bijective if `H¹(L, G)` is trivial. By Hilbert 90, this is the case for `GL_n`, for `SL_n` and
for the diagonalizable group with a free character group, a split torus if the rank is finite. It is
also the case for every torus over `E`, because norms are surjective for finite extensions of `L`.
For `G` commutative the map is a group homomorphism.

Bijectivity fails in general. For instance, a ramified quadratic character of `W_E` is a class with
values in the constant group `ℤ/2` that is not trivial on inertia.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1`: the map `B(G) → H¹(W_E, G(Lˢ))`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1Hom`: this map as a homomorphism, for
  commutative `G`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_mk`: the value of the map on the class of
  `b` is the class of any cocycle that is trivial on inertia and has the value `b` at an element of
  degree `1`.
* `BialgHom.map_kottwitzSetToWeilH1`: naturality in `G`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_injective`: the map is injective.
* `TauCeti.MaxUnramifiedCompletion.mem_range_kottwitzSetToWeilH1_iff`: its image consists of the
  classes with trivial restriction to inertia.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_bijective`: the map is bijective if
  `H¹(L, G)` is trivial.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_generalLinear_bijective`,
  `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_specialLinear_bijective`,
  `TauCeti.torusCommHopfAlgProperty.kottwitzSetToWeilH1_bijective` and
  `TauCeti.MaxUnramifiedCompletion.kottwitzSetToWeilH1_monoidAlgebra_bijective`: the map is
  bijective for `GL_n`, for `SL_n`, for every torus and for the diagonalizable group `D(M)` with
  free character group `M` of arbitrary rank.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 1.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014).
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section III.2.
-/

public section

open AlgHom TensorProduct ValuativeRel

namespace TauCeti.MaxUnramifiedCompletion

open ClassFieldTheory

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*} [Semiring H] [HopfAlgebra E H]

/-! ### The map from `B(G)` -/

variable (E H) in
/-- The inclusion of `G(Breve E)` into `G(Lˢ)`. -/
private noncomputable def pointsInclusion :
    WithConv (H →ₐ[E] Breve E) →* GaloisPoints E H (SeparableClosure (Breve E)) :=
  (GaloisPoints.mapValue H
    (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E)))).toMonoidHom.comp
      (GaloisPoints.equiv E H (Breve E)).toMonoidHom

private theorem pointsInclusion_apply (b : WithConv (H →ₐ[E] Breve E)) :
    pointsInclusion E H b = GaloisPoints.mapValue H
      (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E)))
        (GaloisPoints.equiv E H _ b) :=
  rfl

variable (E H) in
private theorem pointsInclusion_injective : Function.Injective (pointsInclusion E H) :=
  (GaloisPoints.mapValue_injective
    (algebraMap (Breve E) (SeparableClosure (Breve E))).injective).comp
      (GaloisPoints.equiv E H _).injective

/-- The points of `G(Lˢ)` fixed by inertia come from `G(Breve E)`. -/
private theorem mem_range_pointsInclusion {x : GaloisPoints E H (SeparableClosure (Breve E))}
    (hx : ∀ w, continuousWeilDegree E w = 1 → w • x = x) :
    x ∈ Set.range (pointsInclusion E H) := by
  obtain ⟨y, rfl⟩ := mem_range_mapValue_iff.2 (by simpa using hx)
  exact ⟨(GaloisPoints.equiv E H _).symm y, by
    rw [pointsInclusion_apply, MulEquiv.apply_symm_apply]⟩

variable (E H) in
/-- Frobenius on `G(Breve E)` is the action of each element of degree `1`. -/
private theorem pointsInclusion_frobenius {w : WeilGroup E}
    (hw : continuousWeilDegree E w = .ofAdd 1) (b : WithConv (H →ₐ[E] Breve E)) :
    pointsInclusion E H (mapValue (frobenius E : Breve E →ₐ[E] Breve E) b) =
      w • pointsInclusion E H b := by
  rw [pointsInclusion_apply, pointsInclusion_apply, smul_mapValue, ← continuousWeilDegree_apply,
    hw, toAdd_ofAdd, zpow_one, GaloisPoints.smul_equiv]

variable (E H) in
/-- Inertia acts trivially on `G(Breve E)`. -/
private theorem smul_pointsInclusion_of_eq_one (w : WeilGroup E)
    (hw : continuousWeilDegree E w = 1) (b : WithConv (H →ₐ[E] Breve E)) :
    w • pointsInclusion E H b = pointsInclusion E H b :=
  mem_range_mapValue_iff.1 ⟨_, rfl⟩ w (by simpa using hw)

variable (E) in
/-- The Weil group has elements of degree `1`, the arithmetic Frobenius lifts. -/
private theorem exists_continuousWeilDegree_eq : ∃ w, continuousWeilDegree E w = .ofAdd 1 := by
  simpa using surjective_weilDegree E (.ofAdd 1)

variable (E H) in
/-- **The map from Kottwitz's set `B(G)` to the cohomology `H¹(W_E, G(Lˢ))` of the Weil group.** The
class of `b` goes to the class of the cocycle that is trivial on inertia and has the value `b` at
each element of degree `1`, see `kottwitzSetToWeilH1_mk`. -/
noncomputable def kottwitzSetToWeilH1 : KottwitzSet E H →
    NonabelianH1 (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E))) :=
  NonabelianH1.ofTwistedConjClasses (exists_continuousWeilDegree_eq E).choose_spec
    (pointsInclusion_frobenius E H (exists_continuousWeilDegree_eq E).choose_spec)
    (smul_pointsInclusion_of_eq_one E H)

/-- If a cocycle `c` is trivial on inertia and has the value `b` at some element of degree `1`, then
the class of `b` goes to the class of `c`. -/
theorem kottwitzSetToWeilH1_mk {b : WithConv (H →ₐ[E] Breve E)} {w : WeilGroup E}
    (hw : weilDegree E w = .ofAdd 1)
    {c : NonabelianH1.Cocycle (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E)))}
    (hc : ∀ v, weilDegree E v = 1 → c v = 1)
    (hcw : c w = GaloisPoints.mapValue H
      (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E)))
        (GaloisPoints.equiv E H _ b)) :
    kottwitzSetToWeilH1 E H (.mk _ b) = .mk c := by
  have h₀ := (exists_continuousWeilDegree_eq E).choose_spec
  simp only [← continuousWeilDegree_apply] at hw hc
  have hb (v) (hv : continuousWeilDegree E v = 1) := smul_pointsInclusion_of_eq_one E H v hv b
  rw [kottwitzSetToWeilH1]
  refine (NonabelianH1.ofTwistedConjClasses_mk _ _ _ b).trans (congrArg NonabelianH1.mk ?_)
  -- A cocycle that is trivial on inertia has the same value at all elements of degree `1`.
  exact NonabelianH1.Cocycle.ext_of_degree (deg := continuousWeilDegree E) hw
    (fun v hv ↦ (NonabelianH1.Cocycle.ofDegree_apply_of_eq_one h₀ hb hv).trans (hc v hv).symm)
    ((NonabelianH1.Cocycle.ofDegree_apply_of_eq_ofAdd_one h₀ hb hw).trans hcw.symm)

variable (E H) in
/-- The class of `1` goes to the base point. -/
@[simp]
theorem kottwitzSetToWeilH1_one :
    kottwitzSetToWeilH1 E H (.mk _ (1 : WithConv (H →ₐ[E] Breve E))) = 1 := by
  simp [kottwitzSetToWeilH1]

/-- **Naturality in `G`** of the map `B(G) → H¹(W_E, G(Lˢ))`. -/
theorem _root_.BialgHom.map_kottwitzSetToWeilH1 {H' : Type*} [Semiring H'] [HopfAlgebra E H']
    (φ : H →ₐc[E] H') (x : KottwitzSet E H') :
    NonabelianH1.map (.id _) (GaloisPoints.map _ φ) φ.map_weilGroup_smul
        (kottwitzSetToWeilH1 E H' x) =
      kottwitzSetToWeilH1 E H
        (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E) φ x) := by
  rw [AlgHom.TwistedConjClasses.mapDomain_eq_map, kottwitzSetToWeilH1, kottwitzSetToWeilH1]
  exact NonabelianH1.map_ofTwistedConjClasses _ _ _ _ _ _ (.id _) (fun _ ↦ rfl)
    (GaloisPoints.map _ φ) _ _ _ (fun b ↦ by
      rw [pointsInclusion_apply, pointsInclusion_apply, GaloisPoints.map_mapValue,
        GaloisPoints.map_equiv]) x

variable (E H) in
/-- **`B(G) → H¹(W_E, G(Lˢ))` is injective.** -/
theorem kottwitzSetToWeilH1_injective : Function.Injective (kottwitzSetToWeilH1 E H) := by
  rw [kottwitzSetToWeilH1]
  exact NonabelianH1.ofTwistedConjClasses_injective _ _ _ (pointsInclusion_injective E H)
    fun _ ↦ mem_range_pointsInclusion

/-- **The image of `B(G)` in `H¹(W_E, G(Lˢ))`** consists of the classes with trivial restriction to
inertia, the kernel of the degree. -/
theorem mem_range_kottwitzSetToWeilH1_iff
    {x : NonabelianH1 (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E)))} :
    x ∈ Set.range (kottwitzSetToWeilH1 E H) ↔ NonabelianH1.res (weilDegree E).ker x = 1 := by
  rw [kottwitzSetToWeilH1, NonabelianH1.mem_range_ofTwistedConjClasses_iff _ _ _
    fun _ ↦ mem_range_pointsInclusion (E := E) (H := H),
    coe_continuousWeilDegree]

/-- If `H¹(Breve E, G)` is trivial, then so is `H¹` of inertia with values in `G(Lˢ)`. -/
theorem subsingleton_nonabelianH1_ker_weilDegree
    [Subsingleton (GaloisH1 (Breve E) (Breve E ⊗[E] H))] :
    Subsingleton (NonabelianH1 (weilDegree E).ker
      (GaloisPoints E H (SeparableClosure (Breve E)))) := by
  have hφ := GaloisPoints.baseChange_id_bijective E (Breve E) H (SeparableClosure (Breve E))
  refine (NonabelianH1.map_injective_of_surjective
    (ψ := (absoluteGaloisGroupBreveEquivKerWeilDegree E).toContinuousMonoidHom)
    (φ := GaloisPoints.baseChange (Breve E) H (.id E (SeparableClosure (Breve E))))
    (fun g x ↦ ?_) (absoluteGaloisGroupBreveEquivKerWeilDegree E).surjective hφ.injective
    fun x _ ↦ hφ.surjective x).subsingleton
  rw [Subgroup.smul_def, ContinuousMulEquiv.coe_toContinuousMonoidHom,
    coe_absoluteGaloisGroupBreveEquivKerWeilDegree, weilGroup_smul_galoisPoints_def]
  refine GaloisPoints.baseChange_smul (Breve E)
    (σ := weilAction E (inertiaToWeil E (absoluteGaloisGroupBreveEquivInertiaSubgroup E g)))
    (fun y ↦ ?_) x
  simp

variable (E H) in
/-- **`B(G) = H¹(W_E, G(Lˢ))`** if the Galois cohomology `H¹(Breve E, G)` is trivial. -/
theorem kottwitzSetToWeilH1_bijective [Subsingleton (GaloisH1 (Breve E) (Breve E ⊗[E] H))] :
    Function.Bijective (kottwitzSetToWeilH1 E H) := by
  have : Subsingleton (NonabelianH1 (continuousWeilDegree E : WeilGroup E →* Multiplicative ℤ).ker
      (GaloisPoints E H (SeparableClosure (Breve E)))) := by
    rw [coe_continuousWeilDegree]
    exact subsingleton_nonabelianH1_ker_weilDegree
  rw [kottwitzSetToWeilH1]
  exact NonabelianH1.ofTwistedConjClasses_bijective _ _ _ (pointsInclusion_injective E H)
    fun _ ↦ mem_range_pointsInclusion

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
  pointsHom (exists_continuousWeilDegree_eq E).choose_spec
    (pointsInclusion_frobenius E H (exists_continuousWeilDegree_eq E).choose_spec)
    (smul_pointsInclusion_of_eq_one E H)

/-- The homomorphism has the same values as `kottwitzSetToWeilH1`. -/
@[simp]
theorem kottwitzSetToWeilH1Hom_apply (x : KottwitzSet E H) :
    kottwitzSetToWeilH1Hom E H x = kottwitzSetToWeilH1 E H x := by
  rw [kottwitzSetToWeilH1Hom, kottwitzSetToWeilH1]
  exact pointsHom_apply _ _ _ x

end IsCocomm

/-! ### General linear groups, special linear groups, tori and diagonalizable groups -/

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

/-- **`B(T) = H¹(W_E, T(Lˢ))` for every torus `T` over `E`**, by the vanishing of the Galois
cohomology of tori over `Breve E`. -/
theorem _root_.TauCeti.torusCommHopfAlgProperty.kottwitzSetToWeilH1_bijective
    {T : FiniteTypeCommHopfAlgCat.{u, u} E} (hT : torusCommHopfAlgProperty E T) :
    Function.Bijective (kottwitzSetToWeilH1 E T) :=
  have : Subsingleton (GaloisH1 (Breve E) (Breve E ⊗[E] T)) :=
    (hT.baseChange (Breve E)).subsingleton_nonabelianH1_of_isAlgClosed_residueField 𝒪[Breve E]
      (SeparableClosure (Breve E))
  MaxUnramifiedCompletion.kottwitzSetToWeilH1_bijective E T

variable (E) in
/-- **`B(D(M)) = H¹(W_E, D(M)(Lˢ))` for a free abelian group `M`**, where `D(M) = Spec E[M]` is the
diagonalizable group with character group `M`. The rank of `M` is arbitrary. If it is finite, then
`D(M)` is a split torus. -/
theorem kottwitzSetToWeilH1_monoidAlgebra_bijective (M : Type*) [CommGroup M]
    [Module.Free ℤ (Additive M)] :
    Function.Bijective (kottwitzSetToWeilH1 E (MonoidAlgebra E M)) :=
  have : Subsingleton (GaloisH1 (Breve E) (Breve E ⊗[E] MonoidAlgebra E M)) :=
    (MonoidAlgebra.scalarTensorBialgEquiv E (Breve E)
      (G := M)).subsingleton_nonabelianH1_galoisPoints
  kottwitzSetToWeilH1_bijective E _

end TauCeti.MaxUnramifiedCompletion
