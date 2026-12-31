/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Kummer
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses
public import TauCeti.GroupTheory.Divisible.DivisibleSubgroup
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses.Lift
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses.Map
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# The section map of an abelian variety

Let `A` be an abelian variety over a field `k`. A rational point `P ∈ A(k)` has a class of Galois
sections `κ_A(P) ∈ Sect(A/k)` (`AbelianVariety.sectionClass`), the class of the homomorphisms from
the absolute Galois group of `k` to the arithmetic fundamental group of `A` given by `P`. This file
compares `κ_A` with the Kummer maps of étale homomorphisms and with divisibility in `A(k)`.

Let `φ : A ⟶ B` be an étale homomorphism of abelian varieties. If `P, Q ∈ B(k)` have the same class
of Galois sections, then `P - Q ∈ φ(A(k))`: the finite étale cover `y ↦ Q + φ(y)` of `B` has the
rational point `0` over `Q`, so it has a rational point over `P`
(`TauCeti.FiniteEtaleScheme.exists_comp_eq_iff_of_sectionClass_eq`). Equivalently, `P` and `Q` have
the same image under the Kummer map `B(k) → H¹(k, A[φ])`.

For `φ = [n]`, with `n` invertible in `k`, this shows that `P - Q` is divisible by `n` in `A(k)`.
Hence `κ_A` is injective if zero is the only element of `A(k)` divisible by every `n` invertible in
`k`, for instance if `k` has characteristic zero and `A(k)` is finitely generated. By naturality of
the section map, `κ_X` is then injective for every `X` with a monomorphism to `A`.

## Main definitions

* `AbelianVariety.sectionClass`: the section map `κ_A : A(k) → Sect(A/k)`.

## Main results

* `AbelianVariety.exists_mapHom_eq_sub_of_sectionClass_eq` and
  `AbelianVariety.kummerMap_eq_of_sectionClass_eq`: points with the same class of Galois sections
  differ by an element of `φ(A(k))`, and have the same Kummer class.
* `AbelianVariety.exists_nsmul_eq_sub_of_sectionClass_eq`: they differ by an element of `n A(k)`,
  for every `n` invertible in `k`.
* `AbelianVariety.sectionClass_injective`: injectivity of the section map.
* `AbelianVariety.eq_of_sectionClass_eq_of_mono`: injectivity of the section map of a scheme with a
  monomorphism to an abelian variety.

## References

* J. Stix, *Rational points and arithmetic of fundamental groups*, Lecture Notes in Math.
  **2054**, Springer, 2013.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {k : Type u} [Field k] {A B : AbelianVariety k}

private theorem specMap_algebraMap_self (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- The morphism of schemes underlying a point `P ∈ A(k)` is a section of the structure
morphism. -/
theorem Points.toMul_left_comp_hom (P : A.Points k) :
    P.toMul.left ≫ A.toOver.hom = 𝟙 (Spec (.of k)) :=
  (Over.w P.toMul).trans (specMap_algebraMap_self k)

variable {Ω K : Type u} [Field Ω] [IsSepClosed Ω] [Field K] [IsSepClosed K] [Algebra k K]
  [Algebra.IsAlgebraic k K]
  {x : Spec (.of Ω) ⟶ Limits.pullback A.toOver.hom (Spec.algebraMap k K)}
  {x' : Spec (.of Ω) ⟶ A.toScheme} {y : Spec (.of Ω) ⟶ Spec (.of k)}
  (hx : x ≫ Limits.pullback.fst A.toOver.hom (Spec.algebraMap k K) = x')
  (hy : x' ≫ A.toOver.hom = y)

/-- **The section map** `κ_A : A(k) → Sect(A/k)` of an abelian variety: the class of the Galois
sections given by a rational point. -/
noncomputable def sectionClass (P : A.Points k) :
    FiniteEtaleScheme.SectionClasses A.toOver.hom hx hy :=
  FiniteEtaleScheme.sectionClass A.toOver.hom hx hy P.toMul.left
    (Points.toMul_left_comp_hom P)

/-- The section map of an abelian variety is the section map of its underlying scheme over `k`. -/
theorem sectionClass_def (P : A.Points k) :
    sectionClass hx hy P =
      FiniteEtaleScheme.sectionClass A.toOver.hom hx hy P.toMul.left
        (Points.toMul_left_comp_hom P) :=
  (rfl)

/-- If `U` is terminal, then left multiplication by a `U`-valued point `q` of a group object `G` is
induced by an automorphism of the object `G`. -/
private theorem exists_iso_comp_eq_mul {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {U G : C} [GrpObj G] (e : 𝟙_ C ≅ U) (q : U ⟶ G) :
    ∃ t : G ≅ G, ∀ r : U ⟶ G, r ≫ t.hom = q * r := by
  refine ⟨leftTranslation (e.hom ≫ q), fun r ↦ ?_⟩
  rw [comp_leftTranslation_hom, toUnit_unique (toUnit _) e.inv, e.inv_hom_id_assoc]

/-- Translation of `A` by `Q ∈ A(k)`, as an automorphism of the scheme `A` over `k`, described by
its effect on the rational points of `A`. -/
private theorem exists_iso_toMul_comp_eq (Q : A.Points k) :
    ∃ t : A.toOver ≅ A.toOver, ∀ R : A.Points k, R.toMul ≫ t.hom = (Q + R).toMul := by
  have e : 𝟙_ (Over (Spec (.of k))) ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
    eqToIso (congrArg Over.mk (specMap_algebraMap_self k).symm)
  obtain ⟨t, ht⟩ := exists_iso_comp_eq_mul e Q.toMul
  exact ⟨t, fun R ↦ ht R.toMul⟩

/-- **Points with the same class of Galois sections differ by an element of `φ(B(k))`**, for every
étale homomorphism `φ : B ⟶ A` of abelian varieties. -/
theorem exists_mapHom_eq_sub_of_sectionClass_eq (φ : B ⟶ A) [Etale (Hom.toSchemeHom φ)]
    {P Q : A.Points k} (h : sectionClass hx hy P = sectionClass hx hy Q) :
    ∃ R : B.Points k, Points.mapHom k φ R = P - Q := by
  -- The finite étale cover `y ↦ Q + φ(y)`, which sends `R ∈ B(k)` to `Q + φ(R)`.
  obtain ⟨t, ht⟩ := exists_iso_toMul_comp_eq Q
  have hf (R : B.Points k) :
      R.toMul.left ≫ Hom.toSchemeHom φ ≫ t.hom.left = (Q + Points.mapHom k φ R).toMul.left := by
    rw [← ht, Points.toMul_mapHom, Over.comp_left, Over.comp_left, Category.assoc]
  have : IsFinite (Hom.toSchemeHom φ) := .of_isProper_of_locallyQuasiFinite _
  rw [sectionClass_def, sectionClass_def] at h
  -- The cover has the rational point `0` over `Q`, hence a rational point over `P`.
  obtain ⟨l, hl⟩ := (FiniteEtaleScheme.exists_comp_eq_iff_of_sectionClass_eq _ hx hy h
    (Hom.toSchemeHom φ ≫ t.hom.left)).2
      ⟨(0 : B.Points k).toMul.left, by rw [hf, map_zero, add_zero]⟩
  have hw : (Hom.toSchemeHom φ ≫ t.hom.left) ≫ A.toOver.hom = B.toOver.hom := by
    rw [Category.assoc, Over.w]
    exact Over.w (Hom.toOverHom φ)
  let R : B.Points k := .ofMul <| Over.homMk l <| by
    rw [← hw, ← Category.assoc, hl]
    exact Over.w P.toMul
  exact ⟨R, eq_sub_of_add_eq' (Points.ext ((hf R).symm.trans hl))⟩

/-- **The section map refines the Kummer maps.** Points of `A(k)` with the same class of Galois
sections have the same image under the Kummer map `A(k) → H¹(k, B[φ])` of every étale homomorphism
`φ : B ⟶ A` of abelian varieties. -/
theorem kummerMap_eq_of_sectionClass_eq (φ : B ⟶ A) [Etale (Hom.toSchemeHom φ)]
    {P Q : A.Points k} (h : sectionClass hx hy P = sectionClass hx hy Q) :
    kummerMap k φ P = kummerMap k φ Q := by
  rw [← sub_eq_zero, ← map_sub, kummerMap_eq_zero_iff]
  exact exists_mapHom_eq_sub_of_sectionClass_eq hx hy φ h

/-- **Points with the same class of Galois sections differ by a multiple of `n`**, for every `n`
invertible in `k`. -/
theorem exists_nsmul_eq_sub_of_sectionClass_eq {n : ℕ} (hn : (n : k) ≠ 0) {P Q : A.Points k}
    (h : sectionClass hx hy P = sectionClass hx hy Q) : ∃ R : A.Points k, n • R = P - Q := by
  have := A.etale_mulBy_of_intCast_ne_zero (n := n) (by exact_mod_cast hn)
  simpa using exists_mapHom_eq_sub_of_sectionClass_eq hx hy (mulBy A n) h

/-- Over a field of characteristic zero, points with the same class of Galois sections differ by an
element of `A(k)` which is divisible by every positive integer. -/
theorem sub_mem_divisibleSubgroup_of_sectionClass_eq [CharZero k] {P Q : A.Points k}
    (h : sectionClass hx hy P = sectionClass hx hy Q) :
    P - Q ∈ TauCeti.AddCommGroup.divisibleSubgroup (A.Points k) :=
  TauCeti.AddCommGroup.mem_divisibleSubgroup_iff.2 fun _ hn ↦
    exists_nsmul_eq_sub_of_sectionClass_eq hx hy (Nat.cast_ne_zero.2 hn) h

/-- **The section map of an abelian variety is injective** if zero is the only rational point which
is divisible by every integer `n` invertible in `k`. -/
theorem sectionClass_injective
    (hA : ∀ P : A.Points k, (∀ n : ℕ, (n : k) ≠ 0 → ∃ Q, n • Q = P) → P = 0) :
    Function.Injective (sectionClass hx hy) := fun _ _ h ↦
  sub_eq_zero.1 <| hA _ fun _ hn ↦ exists_nsmul_eq_sub_of_sectionClass_eq hx hy hn h

/-- **The section map of an abelian variety over a field of characteristic zero is injective** if
zero is the only rational point divisible by every positive integer, for instance if `A(k)` is
finitely generated (`AddCommGroup.residuallyFinite_of_isAddFG`,
`TauCeti.AddCommGroup.divisibleSubgroup_eq_bot_of_residuallyFinite`). -/
theorem sectionClass_injective_of_divisibleSubgroup_eq_bot [CharZero k]
    (hA : TauCeti.AddCommGroup.divisibleSubgroup (A.Points k) = ⊥) :
    Function.Injective (sectionClass hx hy) := fun _ _ h ↦
  sub_eq_zero.1 <| (AddSubgroup.eq_bot_iff_forall _).1 hA _ <|
    sub_mem_divisibleSubgroup_of_sectionClass_eq hx hy h

/-- **Injectivity of the section map for subschemes of abelian varieties.** Let `X` be a
quasi-compact, quasi-separated and geometrically connected scheme over `k` with a monomorphism, for
instance an immersion, to an abelian variety `A` over `k`. If zero is the only element of `A(k)`
which is divisible by every integer `n` invertible in `k`, then rational points of `X` with the same
class of Galois sections are equal. -/
theorem eq_of_sectionClass_eq_of_mono {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    {p : X ⟶ Spec (.of k)} [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]
    {w : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {w' : Spec (.of Ω) ⟶ X}
    {z : Spec (.of Ω) ⟶ Spec (.of k)}
    (hw : w ≫ Limits.pullback.fst p (Spec.algebraMap k K) = w') (hz : w' ≫ p = z)
    (f : X ⟶ A.toScheme) [Mono f] (hf : f ≫ A.toOver.hom = p)
    (hA : ∀ P : A.Points k, (∀ n : ℕ, (n : k) ≠ 0 → ∃ Q, n • Q = P) → P = 0)
    {a b : Spec (.of k) ⟶ X} {ha : a ≫ p = 𝟙 _} {hb : b ≫ p = 𝟙 _}
    (h : FiniteEtaleScheme.sectionClass p hw hz a ha =
      FiniteEtaleScheme.sectionClass p hw hz b hb) : a = b := by
  -- The points of `A` given by rational points of `X`.
  let P (c : Spec (.of k) ⟶ X) (hc : c ≫ p = 𝟙 _) : A.Points k :=
    .ofMul <| Over.homMk (c ≫ f) <| by
      rw [Category.assoc, hf, hc]
      exact (specMap_algebraMap_self k).symm
  -- Choose the geometric point `0` of `A`.
  let x₀ := Limits.pullbackSection A.toOver.hom (Spec.algebraMap k K)
    (Spec.algebraMap k K ≫ A.zeroSection)
    (by rw [Category.assoc, zeroSection_comp_toOver_hom, Category.comp_id])
  have h' := congrArg (FiniteEtaleScheme.SectionClasses.map (w := x₀) rfl rfl f hf) h
  rw [FiniteEtaleScheme.SectionClasses.map_sectionClass,
    FiniteEtaleScheme.SectionClasses.map_sectionClass] at h'
  have hP : P a ha = P b hb := sectionClass_injective (x := x₀) rfl rfl hA h'
  exact (cancel_mono f).1 congr(($hP).toMul.left)

end TauCeti.AlgebraicGeometry.AbelianVariety
