/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
import TauCeti.Algebra.AlgebraicGroup.Borel.Normalizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Pinning.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# Dominant cocharacters

Let `B` be a Borel subgroup of an affine group `G` and `T` a maximal torus of `B`. A cocharacter
`l` of `G` is *dominant* for `(B, T)` if it factors through `T` and its dynamic parabolic subgroup
`P(l)` contains `B`. If `G` is reductive over an algebraically closed field of characteristic zero,
the second condition says that `⟨α, l⟩ ≥ 0` for every positive root `α`.

The main result is that every cocharacter of such a group `G` is conjugate under `G(k)` to exactly
one dominant cocharacter. Since the conjugates of a cocharacter that lie in `T` form an orbit of the
Weyl group, this is the statement that the dominant cocharacters are representatives of these
orbits. It is proved here without the Weyl group.

* For existence, let `l` be a cocharacter of a maximal torus `J` of `G`, and let `φ` be a regular
  cocharacter of `J`. For large `n` the cocharacter `n l + φ` is regular, and its dynamic parabolic
  subgroup is a Borel subgroup contained in `P(l)`. Conjugate this Borel subgroup and `J` to `B` and
  `T`.
* For uniqueness, let `g` conjugate a dominant cocharacter `μ` to a dominant cocharacter `ν`. The
  parabolic subgroups `P(μ)` and `P(ν)` contain `B` and are conjugate by `g`, so `g` lies in `P(μ)`.
  Since `μ` and `ν` commute, the limit homomorphism `P(μ) → Z(μ)` shows that `ν = μ`.

Coordinate rings reverse arrows: `B ≤ T` says that the subgroup cut out by `B` contains the one cut
out by `T`.

## Main definitions

* `BialgHom.IsDominant`: dominant cocharacters.

## Main results

* `BialgHom.isDominant_cocharacter_iff`: dominance in terms of the positive roots of `B`.
* `BialgHom.IsDominant.conjCocharacter_eq_iff`: conjugate dominant cocharacters are equal.
* `BialgHom.exists_isDominant_conjCocharacter` and
  `BialgHom.existsUnique_isDominant_conjCocharacter_eq`: every cocharacter of a reductive group is
  conjugate to a dominant cocharacter, which is unique.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §§7.1–7.4 and §8.4.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.HopfIdeal

universe u v

namespace BialgHom

section CommRing

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- **Dominant cocharacters.** Let `B` and `T` cut out closed subgroups of an affine group `G`. A
cocharacter `l` of `G` is dominant for `(B, T)` if it factors through `T` and its dynamic parabolic
subgroup `P(l)` contains `B`. The case of interest is that of a Borel subgroup `B` and a maximal
torus `T` of `B`; see `BialgHom.isDominant_cocharacter_iff` for the description by positive
roots. -/
structure IsDominant (l : H →ₐc[R] LaurentPolynomial R) (B T : HopfIdeal R H) : Prop where
  /-- The cocharacter factors through `T`. -/
  apply_eq_zero : ∀ x ∈ T, l x = 0
  /-- The dynamic parabolic subgroup `P(l)` contains `B`. -/
  parabolicDefiningHopfIdeal_le : parabolicDefiningHopfIdeal l ≤ B

namespace IsDominant

variable {l μ ν : H →ₐc[R] LaurentPolynomial R} {B T : HopfIdeal R H}

/-- The conjugate by `g` of a dominant cocharacter is dominant for the conjugate subgroups. -/
theorem conjCocharacter (hl : l.IsDominant B T) (g : WithConv (H →ₐ[R] R)) :
    (l.conjCocharacter g).IsDominant (B.conjugate g) (T.conjugate g) where
  apply_eq_zero x hx := by
    rw [conjCocharacter_apply]
    exact hl.apply_eq_zero _ (HopfIdeal.mem_conjugate.mp hx)
  parabolicDefiningHopfIdeal_le := by
    rw [parabolicDefiningHopfIdeal_conjCocharacter]
    exact HopfIdeal.conjugate_mono g hl.parabolicDefiningHopfIdeal_le

/-- Let `f : G → G'` be a homomorphism of affine groups with coordinate map `φ`. If `l` is dominant
for `(B, T)`, then `f ∘ l` is dominant for `(B', T')` provided that `f` carries `T` into `T'` and
that `B'` lies in the image of `B`, the latter in the sense that a function on `G'` vanishes on `B'`
as soon as its pullback vanishes on `B`. -/
theorem comp {K : Type*} [CommRing K] [HopfAlgebra R K] {B' T' : HopfIdeal R K}
    (hl : l.IsDominant B T) (φ : K →ₐc[R] H) (hB : ∀ x, φ x ∈ B → x ∈ B')
    (hT : ∀ x ∈ T', φ x ∈ T) : (l.comp φ).IsDominant B' T' where
  apply_eq_zero x hx := hl.apply_eq_zero _ (hT x hx)
  parabolicDefiningHopfIdeal_le x hx :=
    hB x (hl.parabolicDefiningHopfIdeal_le (apply_mem_parabolicDefiningHopfIdeal φ l hx))

end IsDominant

end CommRing

section Field

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {B T : HopfIdeal k H.obj}

/-- **Conjugate dominant cocharacters are equal.** Let `B` be a Borel subgroup that is its own
normalizer on rational points, and let `T` be a commutative closed subgroup. A rational point `g`
conjugates a dominant cocharacter `μ` to a dominant cocharacter `ν` exactly when `μ = ν` and `g`
lies in the centralizer `Z(μ)`. For reductive groups in characteristic zero the hypothesis on `B` is
`TauCeti.reductiveCommHopfAlgProperty.mem_quotientPointsSubgroup_of_conjugate_eq_self`. -/
theorem IsDominant.conjCocharacter_eq_iff {μ ν : H.obj →ₐc[k] LaurentPolynomial k}
    [Coalgebra.IsCocomm k (H.obj ⧸ T.toIdeal)]
    (hB : IsBorelOverAlgClosed k H B)
    (hN : ∀ g : WithConv (H →ₐ[k] k), B.conjugate g = B →
      g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k))
    (hμ : μ.IsDominant B T) (hν : ν.IsDominant B T) {g : WithConv (H →ₐ[k] k)} :
    μ.conjCocharacter g = ν ↔ μ = ν ∧ g ∈ levi k μ := by
  refine ⟨?_, fun ⟨h, hg⟩ ↦ h ▸ (conjCocharacter_eq_self_iff μ g).mpr hg⟩
  rintro rfl
  have hP := (hB.conjugate_eq_iff hN hμ.parabolicDefiningHopfIdeal_le
    hν.parabolicDefiningHopfIdeal_le).mp (parabolicDefiningHopfIdeal_conjCocharacter μ g).symm
  have hg : g ∈ parabolic k μ := by
    rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
    exact hP.2
  have h : μ.conjCocharacter g = μ := conjCocharacter_eq_self_of_mem_parabolic_of_mem_levi hg <| by
    rw [← quotientPointsSubgroup_leviDefiningHopfIdeal (A := .of k (LaurentPolynomial k)),
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    rw [genericPoint_self]
    exact hν.apply_eq_zero x
      (leviDefiningHopfIdeal_le_of_forall_apply_eq_zero hμ.apply_eq_zero hx)
  exact ⟨h.symm, (conjCocharacter_eq_self_iff μ g).mp h⟩

/-- For a finite set `s` of nontrivial characters and a cocharacter `ψ` of a split torus, there is a
cocharacter `φ` that pairs to `0` with no element of `s`, and that pairs to a negative integer with
every element of `s` that does so with `ψ`. -/
private theorem exists_regular_forall_pairing_nonneg {ι : Type*}
    {s : Set (Multiplicative (ι →₀ ℤ))} (hs : s.Finite) (h₁ : 1 ∉ s)
    (ψ : Multiplicative (ι →₀ ℤ) →* Multiplicative ℤ) :
    ∃ φ : Multiplicative (ι →₀ ℤ) →* Multiplicative ℤ, ∀ χ ∈ s,
      DiagonalizableGroup.pairing χ φ ≠ 0 ∧
        (0 ≤ DiagonalizableGroup.pairing χ φ → 0 ≤ DiagonalizableGroup.pairing χ ψ) := by
  obtain ⟨φ, hφ⟩ := SplitTorus.exists_forall_pairing_ne_zero hs h₁
  obtain ⟨n, hn⟩ := (hs.image fun χ ↦ |DiagonalizableGroup.pairing χ φ|).bddAbove
  refine ⟨ψ ^ (n + 1) * φ, fun χ hχ ↦ ?_⟩
  have h : |DiagonalizableGroup.pairing χ φ| ≤ n := hn ⟨χ, hχ, rfl⟩
  have h0 := hφ χ hχ
  rw [DiagonalizableGroup.pairing_mul_right, DiagonalizableGroup.pairing_zpow_right]
  generalize DiagonalizableGroup.pairing χ φ = a at h h0
  generalize DiagonalizableGroup.pairing χ ψ = b
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have : (n + 1) * b + a < 0 := by nlinarith
    exact ⟨this.ne, fun h ↦ absurd h this.not_ge⟩
  · simpa using h0
  · exact ⟨by nlinarith, fun _ ↦ hb.le⟩

/-- A cocharacter that factors through the closed subgroup `D(X)` of `G` is given by a homomorphism
`X → ℤ`. -/
private theorem exists_cocharacter_eq {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {H : Type v} [CommRing H] [HopfAlgebra R H] {X : Type*} [CommGroup X]
    {π : H →ₐc[R] MonoidAlgebra R X} (hπ : Function.Surjective π) {l : H →ₐc[R] LaurentPolynomial R}
    (hl : ∀ x, π x = 0 → l x = 0) : ∃ ψ : X →* Multiplicative ℤ, π.cocharacter ψ = l := by
  have hker : (HopfIdeal.kerOfSurjective π hπ).toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom :=
    fun x hx ↦ hl x ((HopfIdeal.mem_kerOfSurjective π hπ).mp hx)
  let g : MonoidAlgebra R X →ₐc[R] LaurentPolynomial R :=
    (Bialgebra.Quotient.liftBialgHom _ l hker).comp
      (HopfIdeal.kerLiftBialgEquiv π hπ).symm.toBialgHom
  have hg (x : H) : g (π x) = l x := by
    rw [BialgHom.comp_apply, BialgEquiv.toBialgHom_eq_ofClass, BialgHom.coe_ofClass,
      HopfIdeal.kerLiftBialgEquiv_symm_apply, Bialgebra.Quotient.liftBialgHom_mk]
  obtain ⟨ψ, hψ⟩ := MonoidAlgebra.mapDomainBialgHom_surjective (R := R)
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp g)
  refine ⟨ψ, BialgHom.ext fun x ↦ (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).injective ?_⟩
  have h := DFunLike.congr_fun (π.toMultiplicativeBialgEquiv_comp_cocharacter ψ) x
  rw [hψ] at h
  exact h.trans (congrArg (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ) (hg x))

section Reductive

variable [CharZero k] (hH : reductiveCommHopfAlgProperty k H)
include hH

/-- **Every cocharacter is conjugate to a dominant one**, for a reductive group over an
algebraically closed field of characteristic zero with a Borel subgroup `B` and a maximal torus `T`
of `B`. -/
theorem exists_isDominant_conjCocharacter (hB : IsBorelOverAlgClosed k H B)
    (hT : IsMaximalTorus k H.obj T) (hBT : B ≤ T) (l : H.obj →ₐc[k] LaurentPolynomial k) :
    ∃ g : WithConv (H →ₐ[k] k), (l.conjCocharacter g).IsDominant B T := by
  have := ((isBorelOverAlgClosed_iff ..).mp hB).1
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  -- The image of `l` lies in a maximal torus `J`, and `l` is given by a cocharacter `ψ` of `J`.
  obtain ⟨J, hJl, hJ⟩ := exists_isMaximalTorus_le H
    (torusCommHopfAlgProperty_quotient_ker (CommHopfAlgCat.ofHom l))
  obtain ⟨S, hS⟩ := hJ.exists_splitMaximalTorus
  rw [← hS] at hJ hJl
  clear hS
  obtain ⟨ψ, rfl⟩ := exists_cocharacter_eq S.surjective (l := l) fun x hx ↦
    (HopfIdeal.mem_ker _).mp (hJl ((S.mem_definingIdeal x).mpr hx))
  -- A regular `φ` close to the ray of `ψ` gives a Borel subgroup `P(φ)` of `P(ψ)` containing `J`.
  obtain ⟨φ, hφ⟩ := exists_regular_forall_pairing_nonneg
    (Derivation.finite_nontrivialAdjointWeights S.coordinateMap.hom)
    (fun h ↦ ((Derivation.mem_nontrivialAdjointWeights ..).mp h).1 rfl) ψ
  have hC := S.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH fun α hα ↦ (hφ α hα).1
  have hψ : (S.coordinateMap.hom.cocharacter ψ).IsDominant
      (parabolicDefiningHopfIdeal (S.coordinateMap.hom.cocharacter φ)) S.definingIdeal :=
    ⟨fun x hx ↦ ker_le_ker_cocharacter _ ψ ((S.mem_definingIdeal x).mp hx),
      (parabolicDefiningHopfIdeal_cocharacter_le_iff _ φ ψ).mpr fun α hα ↦ (hφ α hα).2⟩
  -- Conjugate the Borel pair `(P(φ), J)` to `(B, T)`.
  obtain ⟨g, rfl⟩ := hC.exists_conjugate_eq hB
  obtain ⟨b, hb, rfl⟩ := (hJ.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq hT
    (conjugate_mono g ((parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
      (S.leviDefiningHopfIdeal_cocharacter_le_definingIdeal φ))) hBT
  refine ⟨b * g, ?_⟩
  have h := (hψ.conjCocharacter g).conjCocharacter b
  rwa [conjCocharacter_conjCocharacter, conjugate_eq_self_of_mem_quotientPointsSubgroup _ hb] at h

/-- **Every cocharacter is conjugate to exactly one dominant cocharacter**, for a reductive group
over an algebraically closed field of characteristic zero with a Borel subgroup `B` and a maximal
torus `T` of `B`. -/
theorem existsUnique_isDominant_conjCocharacter_eq (hB : IsBorelOverAlgClosed k H B)
    (hT : IsMaximalTorus k H.obj T) (hBT : B ≤ T) (l : H.obj →ₐc[k] LaurentPolynomial k) :
    ∃! ν : H.obj →ₐc[k] LaurentPolynomial k, ν.IsDominant B T ∧
      ∃ g : WithConv (H →ₐ[k] k), l.conjCocharacter g = ν := by
  have := hT.torus.isCocomm
  obtain ⟨g, hg⟩ := exists_isDominant_conjCocharacter hH hB hT hBT l
  refine ⟨_, ⟨hg, g, rfl⟩, ?_⟩
  rintro _ ⟨hν, g', rfl⟩
  have h : (l.conjCocharacter g).conjCocharacter (g' * g⁻¹) = l.conjCocharacter g' := by
    rw [conjCocharacter_conjCocharacter, inv_mul_cancel_right]
  exact ((hg.conjCocharacter_eq_iff hB
    (fun _ ↦ hH.mem_quotientPointsSubgroup_of_conjugate_eq_self hB) hν).mp h).1.symm

/-- **Dominance in terms of roots.** Let `S` be a split maximal torus of a reductive group in
characteristic zero, and let `B` be a connected closed subgroup containing `S`, for instance a Borel
subgroup. The cocharacter `ψ` of `S` is dominant exactly when `⟨α, ψ⟩ ≥ 0` for every positive root
`α` of `B`. -/
theorem isDominant_cocharacter_iff {r : ℕ} (S : SplitMaximalTorus k H.obj r)
    (hB : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H.obj B))
    (hBS : B ≤ S.definingIdeal) (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    (S.coordinateMap.hom.cocharacter ψ).IsDominant B S.definingIdeal ↔
      ∀ α, S.IsPositiveRoot B α → 0 ≤ DiagonalizableGroup.pairing (.ofAdd α) ψ := by
  have hS (x) (hx : x ∈ S.definingIdeal) : S.coordinateMap.hom.cocharacter ψ x = 0 :=
    ker_le_ker_cocharacter _ ψ ((S.mem_definingIdeal x).mp hx)
  refine ⟨fun hψ α hα ↦ ?_, fun hψ ↦ ⟨hS, ?_⟩⟩
  · rw [S.isPositiveRoot_iff] at hα
    exact ((S.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ).mp
      ((S.isPositiveRoot_iff _ α).mpr ⟨hα.1, fun x hx ↦
        lieSubalgebra_antitone hψ.parabolicDefiningHopfIdeal_le (hα.2 x hx)⟩)).2
  · -- As `B` is connected, it suffices that its Lie algebra lies in that of `P(ψ)`.
    refine le_of_lieSubalgebra_le_of_geometricallyConnected hB ?_
    rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
      S.lieSubalgebra_eq_sup_iSup_isPositiveRoot hH hBS]
    refine sup_le (lieSubalgebra_antitone ((parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _
      ).trans (S.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ))) ?_
    rw [Submodule.map_le_iff_le_comap]
    exact iSup₂_le fun α hα ↦ ((S.isPositiveRoot_iff _ α).mp
      ((S.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ).mpr
        ⟨((S.isPositiveRoot_iff B α).mp hα).1, hψ α hα⟩)).2

end Reductive

end Field

end BialgHom
