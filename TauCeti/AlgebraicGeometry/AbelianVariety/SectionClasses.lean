/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Kummer
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses.Map
public import TauCeti.GroupTheory.Divisible.DivisibleSubgroup
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses.GroupScheme
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# The section map of an abelian variety

Let `A` be an abelian variety over a field `k`. A rational point `P ∈ A(k)` has a class of Galois
sections `κ_A(P) ∈ Sect(A/k)` (`AbelianVariety.sectionClass`), the class of the homomorphisms from
the absolute Galois group of `k` to the arithmetic fundamental group of `A` given by `P`. This file
compares `κ_A` with the Kummer maps of étale homomorphisms and with divisibility in `A(k)`.

Let `φ : A ⟶ B` be an étale homomorphism of abelian varieties. If `P, Q ∈ B(k)` have the same class
of Galois sections, then `P - Q ∈ φ(A(k))`. This is the case of abelian varieties of a statement for
finite étale homomorphisms of group schemes
(`TauCeti.FiniteEtaleScheme.exists_comp_eq_inv_mul_of_sectionClass_eq`). Equivalently, `P` and `Q`
have the same image under the Kummer map `B(k) → H¹(k, A[φ])`.

For `φ = [n]`, with `n` invertible in `k`, this shows that `P - Q` is divisible by `n` in `A(k)`.
Hence `κ_A` is injective if zero is the only element of `A(k)` divisible by every `n` invertible in
`k`, for instance if `k` has characteristic zero and `A(k)` is finitely generated. By naturality of
the section map, `κ_X` is then injective for every `X` with a universally injective morphism to `A`,
for instance a monomorphism.

## Main definitions

* `AbelianVariety.sectionClass`: the section map `κ_A : A(k) → Sect(A/k)`.

## Main results

* `AbelianVariety.map_sectionClass`: naturality of the section map for homomorphisms.
* `AbelianVariety.exists_mapHom_eq_sub_of_sectionClass_eq` and
  `AbelianVariety.kummerMap_eq_of_sectionClass_eq`: points with the same class of Galois sections
  differ by an element of `φ(A(k))`, and have the same Kummer class.
* `AbelianVariety.exists_nsmul_eq_sub_of_sectionClass_eq`: they differ by an element of `n A(k)`,
  for every `n` invertible in `k`.
* `AbelianVariety.sectionClass_injective`: injectivity of the section map.
* `AbelianVariety.eq_of_sectionClass_eq_of_universallyInjective`: injectivity of the section map of
  a scheme with a universally injective morphism to an abelian variety.

## References

* J. Stix, *Rational points and arithmetic of fundamental groups*, Lecture Notes in Math.
  **2054**, Springer, 2013.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {k : Type u} [Field k] {A B : AbelianVariety k}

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

/-- **The section map is natural in the abelian variety**: a homomorphism `φ : A ⟶ B` sends the
class `κ_A(P)` of a rational point `P` of `A` to the class `κ_B(φ(P))`. -/
@[simp]
theorem map_sectionClass {Ω' K' : Type u} [Field Ω'] [IsSepClosed Ω'] [Field K'] [IsSepClosed K']
    [Algebra k K'] [Algebra.IsAlgebraic k K']
    {w : Spec (.of Ω') ⟶ Limits.pullback B.toOver.hom (Spec.algebraMap k K')}
    {w' : Spec (.of Ω') ⟶ B.toScheme} {z : Spec (.of Ω') ⟶ Spec (.of k)}
    (hw : w ≫ Limits.pullback.fst B.toOver.hom (Spec.algebraMap k K') = w')
    (hz : w' ≫ B.toOver.hom = z) (φ : A ⟶ B) (P : A.Points k) :
    FiniteEtaleScheme.SectionClasses.map hw hz (Hom.toSchemeHom φ) (Hom.toSchemeHom_comp_hom φ)
      (sectionClass hx hy P) = sectionClass hw hz (Points.mapHom k φ P) := by
  simp only [sectionClass_def, FiniteEtaleScheme.SectionClasses.map_sectionClass,
    Points.toMul_mapHom, Over.comp_left]

/-- **Points with the same class of Galois sections differ by an element of `φ(B(k))`**, for every
étale homomorphism `φ : B ⟶ A` of abelian varieties. -/
theorem exists_mapHom_eq_sub_of_sectionClass_eq (φ : B ⟶ A) [Etale (Hom.toSchemeHom φ)]
    {P Q : A.Points k} (h : sectionClass hx hy P = sectionClass hx hy Q) :
    ∃ R : B.Points k, Points.mapHom k φ R = P - Q := by
  have : IsFinite (Hom.toSchemeHom φ) := .of_isProper_of_locallyQuasiFinite _
  -- Regard points of `A` as morphisms from the unit object of the category of schemes over `k`.
  let e : 𝟙_ (Over (Spec (.of k))) ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
    Over.isoMk (Iso.refl _) (by
      rw [Over.tensorUnit_hom]
      exact (Category.id_comp _).trans (Spec.map_algebraMap_self k))
  have he (S : A.Points k) : (e.hom ≫ S.toMul).left = S.toMul.left := by simp [e]
  obtain ⟨R, hR⟩ := FiniteEtaleScheme.exists_comp_eq_inv_mul_of_sectionClass_eq hx hy
    (Hom.toOverHom φ) (P := e.hom ≫ P.toMul) (Q := e.hom ≫ Q.toMul)
    (by simpa only [he, sectionClass_def] using h)
  refine ⟨.ofMul (e.inv ≫ R), Additive.toMul.injective ?_⟩
  rw [Points.toMul_mapHom, toMul_ofMul, Category.assoc, hR, MonObj.comp_mul, GrpObj.comp_inv,
    e.inv_hom_id_assoc, e.inv_hom_id_assoc, toMul_sub, div_eq_inv_mul]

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

/-- **Injectivity of the section map for schemes over abelian varieties.** Let `X` be a
quasi-compact, quasi-separated and geometrically connected scheme over `k` with a universally
injective morphism, for instance an immersion, to an abelian variety `A` over `k`. If zero is the
only element of `A(k)` which is divisible by every integer `n` invertible in `k`, then rational
points of `X` with the same class of Galois sections are equal. -/
theorem eq_of_sectionClass_eq_of_universallyInjective {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] {p : X ⟶ Spec (.of k)}
    [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]
    {w : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {w' : Spec (.of Ω) ⟶ X}
    {z : Spec (.of Ω) ⟶ Spec (.of k)}
    (hw : w ≫ Limits.pullback.fst p (Spec.algebraMap k K) = w') (hz : w' ≫ p = z)
    (f : X ⟶ A.toScheme) [UniversallyInjective f] (hf : f ≫ A.toOver.hom = p)
    (hA : ∀ P : A.Points k, (∀ n : ℕ, (n : k) ≠ 0 → ∃ Q, n • Q = P) → P = 0)
    {a b : Spec (.of k) ⟶ X} {ha : a ≫ p = 𝟙 _} {hb : b ≫ p = 𝟙 _}
    (h : FiniteEtaleScheme.sectionClass p hw hz a ha =
      FiniteEtaleScheme.sectionClass p hw hz b hb) : a = b := by
  -- The points of `A` given by rational points of `X`.
  let P (c : Spec (.of k) ⟶ X) (hc : c ≫ p = 𝟙 _) : A.Points k :=
    .ofMul <| Over.homMk (c ≫ f) <| by
      rw [Category.assoc, hf, hc]
      exact (Spec.map_algebraMap_self k).symm
  have hPleft (c : Spec (.of k) ⟶ X) (hc : c ≫ p = 𝟙 _) : (P c hc).toMul.left = c ≫ f := by
    simp [P]
  -- Choose the geometric point `0` of `A`.
  let x₀ := Limits.pullbackSection A.toOver.hom (Spec.algebraMap k K)
    (Spec.algebraMap k K ≫ A.zeroSection)
    (by rw [Category.assoc, zeroSection_comp_toOver_hom, Category.comp_id])
  have h' := congrArg (FiniteEtaleScheme.SectionClasses.map (w := x₀) rfl rfl f hf) h
  rw [FiniteEtaleScheme.SectionClasses.map_sectionClass,
    FiniteEtaleScheme.SectionClasses.map_sectionClass] at h'
  have hP : P a ha = P b hb := sectionClass_injective (x := x₀) rfl rfl hA <| by
    simpa only [sectionClass_def, hPleft] using h'
  -- A universally injective morphism is injective on field-valued points.
  have hinj := (tfae_universallyInjective f).out 1 2
  exact hinj.1 ‹_› k <| by simpa only [hPleft] using congr(($hP).toMul.left)

end TauCeti.AlgebraicGeometry.AbelianVariety
