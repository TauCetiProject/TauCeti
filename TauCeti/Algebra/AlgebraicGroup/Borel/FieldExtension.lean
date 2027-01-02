/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Form
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.AlgHom
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Reduction
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Reduction
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.BaseChange
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Borel subgroups under an extension of algebraically closed fields

Let `k ⊆ K` be algebraically closed fields, let `G` be an affine group of finite type over `k`
and let `B` be a Borel subgroup of `G`. Then the base change `B_K` is a Borel subgroup of `G_K`.
Consequently, over an arbitrary field the two notions of Borel subgroup in Tau Ceti agree: a
Borel subgroup in the sense of `TauCeti.HopfIdeal.IsBorel`, which tests only the base change to
an algebraic closure, is a Borel subgroup over the base in the sense of
`TauCeti.HopfIdeal.IsBorelOver`, which tests every geometric fiber.

The proof uses the completeness of `G/B`. For reduced `G`, Chevalley's coset criterion gives a
vector `m` of a finite-dimensional representation whose projective orbit scheme represents `G/B`
(`TauCeti.Comodule.fppfHomogeneousQuotientIsoProjectiveOrbitPoints`). This orbit is proper, so
it is closed in projective space. The coset criterion survives extension of scalars
(`TauCeti.Comodule.coset_baseChangeHopfIdeal_eq_iff_exists_units_matrixCoefficient`), so the orbit
of `1 ⊗ m` represents `G_K/B_K`, and the orbit morphism of `1 ⊗ m` is the base change of that of
`m` (`TauCeti.Comodule.isPullback_projectiveOrbitMap_baseChange`), so its image is closed as well.
Hence `G_K/B_K` is proper, and `B_K` contains a Borel subgroup `B'` of `G_K`
(`TauCeti.HopfIdeal.exists_le_isBorelOverAlgClosed_of_isProper_projectiveOrbitToSpec`). As `B_K`
is smooth, connected and solvable (`TauCeti.HopfIdeal.IsBorelCandidate.baseChange`), the
maximality of `B'` gives `B_K = B'`.

A group that is not reduced has the same Borel subgroups as its reduction
(`TauCeti.HopfIdeal.isBorelOverAlgClosed_comapOfSurjective_iff`), and over an algebraically
closed field the reduction of `G` stays reduced after any extension of scalars.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.baseChange`: a Borel subgroup over an algebraically
  closed field stays a Borel subgroup over every algebraically closed extension.
* `TauCeti.HopfIdeal.isBorelOverAlgClosed_baseChangeHopfIdeal_iff`: a closed subgroup over an
  algebraically closed field is a Borel subgroup exactly when its base change is.
* `TauCeti.HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange_of_isAlgClosed`: a closed subgroup
  over a field `k` is a Borel subgroup exactly when it is one over any given algebraically closed
  extension of `k`.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.mapScalarsHopfIdeal`: Borel subgroups are preserved by
  base change along homomorphisms of algebraically closed extensions, such as automorphisms. See
  also `TauCeti.HopfIdeal.isBorelOverAlgClosed_mapScalarsHopfIdeal_algEquiv_iff`.
* `TauCeti.HopfIdeal.IsBorel.isBorelOver` and `TauCeti.HopfIdeal.isBorelOver_iff_isBorel`: over a
  field, the Borel subgroups over the base are the Borel subgroups.
* `TauCeti.HopfIdeal.IsBorelOver.isBorel_of_baseChange`: a closed subgroup that becomes a Borel
  subgroup over an extension field is a Borel subgroup.
* `TauCeti.HopfIdeal.IsBorel.isBorel_twist`: the twist of a Borel subgroup which is preserved by the
  cocycle of a form is a Borel subgroup of the form.
* `TauCeti.HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed`: the same comparison over an
  algebraically closed field, where no base change is needed.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 17.a and Theorem 17.16.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Corollary 11.2.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

attribute [local instance] Comodule.exteriorPower

section AlgClosed

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

/-- The base change of a Borel subgroup of a reduced group, along an extension of algebraically
closed fields, is a Borel subgroup. The general case reduces to this one. -/
private theorem IsBorelOverAlgClosed.baseChange_of_isReduced
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} [_root_.IsReduced H] {I : HopfIdeal k H}
    (hI : IsBorelOverAlgClosed k H I) :
    IsBorelOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  obtain ⟨_, hmin⟩ := (isBorelOverAlgClosed_iff k H I).mp hI
  have := Algebra.FiniteType.isNoetherianRing k H
  -- Chevalley's coset criterion: a line whose orbit represents `G/B`.
  obtain ⟨V, n, hV, m, hm, hcoset⟩ :=
    I.exists_finite_subcomodule_exteriorPower_coset_matrixCoefficient.{u, u, u}
      (IsNoetherian.noetherian I.toIdeal)
  let : Module.Finite k V := hV
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup (⋀[k]^n V) := Module.addCommMonoidToAddCommGroup k
  let e := Comodule.fppfHomogeneousQuotientIsoProjectiveOrbitPoints I m hm hcoset
  -- `G/B` is proper, so the orbit of `m` is closed, and so is the orbit of `1 ⊗ m` over `K`.
  have : IsProper (Comodule.projectiveOrbitToSpec (H := H) m hm) :=
    hI.isProper_projectiveOrbitToSpec_of_le le_rfl e
  have hclosed := Comodule.isClosed_range_projectiveOrbitMap_of_isProper (H := H) m hm
  let := Comodule.baseChange (R := k) (H := H) (M := ⋀[k]^n V) K
  have hclosedK := Comodule.isClosed_range_projectiveOrbitMap_baseChange (S := K) m hm hclosed
  let HK := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  have : IsProper (Comodule.projectiveOrbitToSpec (H := HK) ((1 : K) ⊗ₜ[k] m) hm.one_tmul) :=
    (Comodule.isProper_projectiveOrbitToSpec_iff_isClosed _ _).mpr hclosedK
  -- The orbit of `1 ⊗ m` represents `G_K/B_K`, which is therefore proper.
  let eK := Comodule.fppfHomogeneousQuotientIsoProjectiveOrbitPoints (H := HK.obj)
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) ((1 : K) ⊗ₜ[k] m) hm.one_tmul
    (Comodule.coset_baseChangeHopfIdeal_eq_iff_exists_units_matrixCoefficient I m hcoset)
  obtain ⟨B, hB, hle⟩ := exists_le_isBorelOverAlgClosed_of_isProper_projectiveOrbitToSpec _ eK
  -- `B_K` is a Borel candidate containing the Borel subgroup `B`, so it is `B`.
  have hcand : IsBorelCandidate K HK (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) :=
    hmin.prop.baseChange
  rwa [((isBorelOverAlgClosed_iff _ _ _).mp hB).2.eq_of_le hcand hle]

/-- **A Borel subgroup stays a Borel subgroup after an extension of algebraically closed
fields.** If `I` cuts out a Borel subgroup `B` of a finite-type affine group `G` over an
algebraically closed field `k`, and `K` is an algebraically closed field containing `k`, then
the base change of `I` cuts out a Borel subgroup `B_K` of `G_K`. -/
theorem IsBorelOverAlgClosed.baseChange {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I : HopfIdeal k H} (hI : IsBorelOverAlgClosed k H I) :
    IsBorelOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  obtain ⟨_, hmin⟩ := (isBorelOverAlgClosed_iff k H I).mp hI
  -- Pass to the reduction `G_red` of `G`, which contains every Borel candidate.
  let R := reduction k H
  have hRI : R ≤ I := by
    have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H I) :=
      (smoothCommHopfAlgProperty_iff _).mp hmin.prop.smooth
    have : _root_.IsReduced (H ⧸ I.toIdeal) := isReduced_of_smooth k _
    exact reduction_le_of_isReduced_quotient k H I
  have hred := (hI.map_of_le hRI).baseChange_of_isReduced (K := K)
  -- Over `K`, the base change of `G_red` still contains every Borel candidate of `G_K`.
  let qK :=
    FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) (FiniteTypeCommHopfAlgCat.mkQuotient H R)
  have hqK : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom qK) :=
    CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)
  -- `toBialgHom qK` is the base change of the quotient map `H ⟶ H ⧸ R`, so `I_K` is the
  -- pullback along `qK` of the base change of the image of `I` in the reduction.
  rw [← CommHopfAlgCat.comapOfSurjective_baseChangeHopfIdeal_map_mkBialgHom hRI]
  refine (isBorelOverAlgClosed_comapOfSurjective_iff qK hqK (fun J hJ ↦ ?_) _).mpr hred
  -- A Borel candidate is smooth, hence reduced, so it is contained in the base change of `G_red`.
  have : Algebra.Smooth K (FiniteTypeCommHopfAlgCat.quotient _ J) :=
    (smoothCommHopfAlgProperty_iff _).mp hJ.smooth
  have : _root_.IsReduced ((K ⊗[k] H) ⧸ J.toIdeal) := isReduced_of_smooth K _
  -- `toBialgHom qK` is the base change of the quotient map, bundled in `FiniteTypeCommHopfAlgCat`.
  exact (CommHopfAlgCat.kerOfSurjective_baseChangeMap_mkQuotient R hqK).le.trans
    (CommHopfAlgCat.baseChangeHopfIdeal_reduction_le_of_isReduced_quotient J)

/-- **Base change of Borel subgroups along a homomorphism of algebraically closed fields.** Let
`f : K →ₐ[R] L` be a homomorphism of `R`-algebras, for instance an automorphism of an algebraic
closure of a field `R`. The base change along `f` of a Borel subgroup of `G_K` is a Borel subgroup
of `G_L`. -/
theorem IsBorelOverAlgClosed.mapScalarsHopfIdeal {R K L : Type u} [CommRing R] [Field K]
    [Field L] [IsAlgClosed L] [Algebra R K] [Algebra R L] (f : K →ₐ[R] L)
    {H : FiniteTypeCommHopfAlgCat.{u, u} R}
    {I : HopfIdeal K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)}
    (hI : IsBorelOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) I) :
    IsBorelOverAlgClosed L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)
      (CommHopfAlgCat.mapScalarsHopfIdeal f I) := by
  have : IsAlgClosed K := ((isBorelOverAlgClosed_iff _ _ _).mp hI).1
  let _ : Algebra K L := f.toRingHom.toAlgebra
  have : IsScalarTower R K L := .of_algHom f
  rw [FiniteTypeCommHopfAlgCat.mapScalarsHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso f
    f.algebraMap_toAlgebra_apply]
  exact (hI.baseChange (K := L)).comapOfIso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) R L H).symm

/-- Transport along an isomorphism of algebraically closed fields preserves and reflects Borel
subgroups.

This is not a `simp` lemma: `isBorelOverAlgClosed_iff` unfolds `IsBorelOverAlgClosed` on the
left-hand side, so the statement is never in `simp`-normal form. -/
theorem isBorelOverAlgClosed_mapScalarsHopfIdeal_algEquiv_iff {R K L : Type u} [CommRing R]
    [Field K] [Field L] [Algebra R K] [Algebra R L] (e : K ≃ₐ[R] L)
    {H : FiniteTypeCommHopfAlgCat.{u, u} R}
    {I : HopfIdeal K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)} :
    IsBorelOverAlgClosed L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)
        (CommHopfAlgCat.mapScalarsHopfIdeal (e : K →ₐ[R] L) I) ↔
      IsBorelOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : IsAlgClosed L := ((isBorelOverAlgClosed_iff _ _ _).mp h).1
    have : IsAlgClosed K := .of_ringEquiv L K e.symm.toRingEquiv
    simpa using h.mapScalarsHopfIdeal (e.symm : L →ₐ[R] K)
  · have : IsAlgClosed K := ((isBorelOverAlgClosed_iff _ _ _).mp h).1
    have : IsAlgClosed L := .of_ringEquiv K L e.toRingEquiv
    exact h.mapScalarsHopfIdeal (e : K →ₐ[R] L)

variable [IsAlgClosed k]

/-- **Borel subgroups and extensions of algebraically closed fields.** For an extension `K` of an
algebraically closed field `k` that is itself algebraically closed, a closed subgroup of a
finite-type affine group over `k` is a Borel subgroup exactly when its base change to `K` is. -/
theorem isBorelOverAlgClosed_baseChangeHopfIdeal_iff {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (I : HopfIdeal k H) :
    IsBorelOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) ↔
      IsBorelOverAlgClosed k H I := by
  refine ⟨fun hI ↦ ?_, IsBorelOverAlgClosed.baseChange⟩
  obtain ⟨_, hmin⟩ := (isBorelOverAlgClosed_iff _ _ _).mp hI
  refine (isBorelOverAlgClosed_iff k H I).mpr
    ⟨inferInstance, hmin.prop.of_baseChange, fun J hJ hJI ↦ ?_⟩
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := K)] at hJI ⊢
  exact hmin.le_of_le hJ.baseChange hJI

end AlgClosed

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {I : HopfIdeal k H}

/-- **The geometric test for a Borel subgroup does not depend on the algebraically closed
extension.** For every algebraically closed field `K` over `k`, the Hopf ideal `I` cuts out a Borel
subgroup exactly when its base change to `K` cuts out a Borel subgroup over `K`. The definition uses
an algebraic closure of `k`. -/
theorem isBorel_iff_isBorelOverAlgClosed_baseChange_of_isAlgClosed (K : Type u) [Field K]
    [Algebra k K] [IsAlgClosed K] :
    IsBorel k H I ↔
      IsBorelOverAlgClosed K
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) (FiniteTypeCommHopfAlgCat.of k H))
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  -- Embed the algebraic closure into `K` and change the base in two steps.
  let φ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure k) K := φ.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  let H' := FiniteTypeCommHopfAlgCat.of k H
  let e := FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := AlgebraicClosure k) k K H'
  refine (isBorel_iff_isBorelOverAlgClosed_baseChange k H I).trans <|
    (isBorelOverAlgClosed_baseChangeHopfIdeal_iff (K := K) _).symm.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact FiniteTypeCommHopfAlgCat.comapOfSurjective_baseChangeTowerIso_inv
      (E := AlgebraicClosure k) k K H' I ▸ h.comapOfIso e.symm
  · exact FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal
      (E := AlgebraicClosure k) k K H' I ▸ h.comapOfIso e

/-- **A Borel subgroup over a field is a Borel subgroup over the base.** If the base change of `I`
to an algebraic closure of `k` is a Borel subgroup, then `I` cuts out a smooth closed subgroup
whose base change to every algebraically closed field over `k` is a Borel subgroup. This is the
converse of `TauCeti.HopfIdeal.IsBorelOver.isBorel`. -/
theorem IsBorel.isBorelOver (hI : IsBorel k H I) : IsBorelOver k H I :=
  IsBorelOver.mk ((smoothCommHopfAlgProperty_iff _).mp hI.isBorelCandidate.smooth)
    fun K _ _ _ ↦ (isBorel_iff_isBorelOverAlgClosed_baseChange_of_isAlgClosed K).mp hI

/-- **Being a Borel subgroup descends along a field extension.** If the base change of `I` to an
extension `L` of `k` is a Borel subgroup, then `I` cuts out a Borel subgroup. -/
theorem IsBorelOver.isBorel_of_baseChange {L : Type u} [Field L] [Algebra k L]
    (hI : IsBorelOver L (CommHopfAlgCat.baseChange (K := L) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I)) : IsBorel k H I := by
  -- Test over an algebraic closure of `L`, which is an algebraically closed extension of `k`.
  let K := AlgebraicClosure L
  let H' := FiniteTypeCommHopfAlgCat.of k H
  exact (isBorel_iff_isBorelOverAlgClosed_baseChange_of_isAlgClosed K).mpr <|
    FiniteTypeCommHopfAlgCat.comapOfSurjective_baseChangeTowerIso_inv (E := L) k K H' I ▸
      (hI.geometricFiber K).comapOfIso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso k K H').symm

/-- **A Borel subgroup which the cocycle preserves descends to the form.** Let `I` cut out a Borel
subgroup `B` of `G` over `k`, and let `G₁` be a form of `G` with an isomorphism `e` over a Galois
extension `L` of `k`. If the values of the cocycle of `G₁` map `B_L` into itself, then the twist of
`B` is a Borel subgroup of `G₁` over `k`. -/
theorem IsBorel.isBorel_twist {L : Type u} [Field L] [Algebra k L] [IsGalois k L]
    {H₁ : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H₁] (hI : IsBorel k H I)
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
    (he : ∀ (σ : L ≃ₐ[k] L), ∀ x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := L) I,
      (e.formCocycle σ).asIso.hom.hom x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := L) I) :
    (I.twist e he).IsBorel k H₁ :=
  (I.baseChangeHopfIdeal_twist e he ▸
    (hI.isBorelOver.baseChange L).comapOfIso e).isBorel_of_baseChange

/-- Over a field, a closed subgroup is a Borel subgroup over the base exactly when it is a Borel
subgroup, that is, exactly when its base change to an algebraic closure is a Borel subgroup. -/
theorem isBorelOver_iff_isBorel : IsBorelOver k H I ↔ IsBorel k H I :=
  ⟨IsBorelOver.isBorel, IsBorel.isBorelOver⟩

/-- Over an algebraically closed field, a closed subgroup is a Borel subgroup over the base exactly
when it is a Borel subgroup, that is, maximal among the smooth connected solvable closed
subgroups. -/
theorem isBorelOver_iff_isBorelOverAlgClosed [IsAlgClosed k] :
    IsBorelOver k H I ↔ IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I :=
  (isBorelOver_iff_isBorel.trans (isBorel_iff_isBorelOverAlgClosed_baseChange k H I)).trans
    (isBorelOverAlgClosed_baseChangeHopfIdeal_iff (H := FiniteTypeCommHopfAlgCat.of k H) I)

end Field

end TauCeti.HopfIdeal
