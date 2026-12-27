/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification.Hom
public import TauCeti.RepresentationTheory.Irreducible.Absolute.InvariantLineOn
public import TauCeti.RingTheory.Henselian.Teichmuller.Character
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Minimal lifts of a two-dimensional residual representation

Let a group `G` act by ring automorphisms on a commutative ring `R`; the case of interest is the
absolute Galois group `G_ℚ` acting on the algebraic integers, with the decomposition group `D_Q`
and the inertia group `I_Q` of a prime `Q` given by the stabilizer of `Q` and by `Q.inertia G`.
Fix a residual representation `ρbar : G →* GL₂(k)` over a field `k` (finite, of odd
characteristic `p`, in applications), a local coefficient ring `A` and an identification
`e : A/𝔪_A ≃ k` of its residue field with `k`. Following Calegari–Geraghty (Definition 3.1, with
no auxiliary Taylor–Wiles primes), a lift `ρ : G →* GL₂(A)` of `ρbar` is **minimal** if

* it reduces to `ρbar` through `e`;
* its determinant takes values in the `(|k| - 1)`-st roots of unity;
* it is unramified at every prime number `ℓ` at which `ρbar` is unramified;
* at a prime `Q` above a prime number `ℓ` at which `ρbar` ramifies and which is *vexing*
  (`MonoidHom.IsVexingAt`: `ℓ ≡ -1 mod p`, `ρbar` absolutely irreducible on `D_Q` and absolutely
  reducible on `I_Q`), reduction is injective on the inertial image `ρ(I_Q)`;
* at a prime `Q` above a prime number `ℓ` at which `ρbar` ramifies and with `ρbar` absolutely
  reducible on `D_Q`, the inertia invariants `(A²)^{I_Q}` are a free rank-one direct summand of
  `A²`.

The last two cases are disjoint, since a vexing prime has absolutely irreducible decomposition
action. Over a ring which is not a field, the inertia invariants themselves, and not only their
rank, are constrained: over `A = ℤ/9` with inertia acting through `diag(4, 1)` they are
`3A e₁ ⊕ A e₂` (see `TauCeti.NumberTheory.GaloisRepresentation.InertiaInvariants`).

When `A` is Henselian with finite residue field, the determinant condition says that the
determinant of a minimal lift is the Teichmüller lift of the residual determinant
(`TauCeti.det_comp_eq_teichmullerCharacter_iff`): `|k| - 1` is prime to `p`, so above each
residual value there is a unique `(|k| - 1)`-st root of unity. Without it, a lift such as
`4 ∈ (ℤ/9)ˣ` of the residual determinant `1 ∈ 𝔽₃ˣ` would be allowed although `4² ≠ 1`.

## Main definitions

* `MonoidHom.IsVexingAt ρbar ℓ Q`: `(ℓ : k) = -1`, `ρbar` is absolutely irreducible on the
  stabilizer of `Q` and absolutely reducible on `Q.inertia G`. That `Q` is prime and lies over
  `(ℓ)` are separate hypotheses wherever the predicate is used.
* `MonoidHom.IsMinimalLift ρ R e ρbar`: `ρ` is a minimal lift of `ρbar`.

## Main results

* `MonoidHom.isVexingAt_iff_dvd`: in characteristic `p`, the congruence `ℓ ≡ -1 mod p`.
* `MonoidHom.isVexingAt_smul_iff`, `MonoidHom.isVexingAt_conj_iff`: being vexing does not depend
  on the prime in a Galois orbit, nor on conjugating `ρbar`.
* `TauCeti.det_comp_eq_teichmullerCharacter_iff`,
  `MonoidHom.IsMinimalLift.det_comp_eq_teichmullerCharacter`: over a Henselian local ring with
  finite residue field, the determinant of a lift of any rank is the Teichmüller lift of `det ρbar`
  exactly when its values are `(|k| - 1)`-st roots of unity, as they are for a minimal lift.
* `MonoidHom.IsMinimalLift.bijOn_image_inertia`: at a vexing prime, reduction identifies the
  inertial image of `ρ` with that of `ρbar`.
* `MonoidHom.isMinimalLift_conj_iff`: conjugating `ρ` by a matrix over `A` and `ρbar` by its
  reduction does not change minimality; the fixed line and its complement move by that matrix.
* `MonoidHom.isMinimalLift_conj_iff_of_map_eq_one`: in particular, a lift strictly equivalent to a
  minimal lift, that is, conjugate to it by a matrix reducing to the identity, is minimal.
* `MonoidHom.isMinimalLift_iff_of_field`: over a field `K`, a lift is minimal exactly when the
  inertia invariants at the ramified primes with absolutely reducible decomposition action are
  lines; in particular `ρbar` is a minimal lift of itself exactly when this holds for `ρbar`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §3.1, Definition 3.1.
-/

public section

open Matrix IsLocalRing Pointwise

namespace MonoidHom

variable {G : Type*} [Group G] {R : Type*} [CommRing R] [MulSemiringAction G R]

section Vexing

variable {k : Type*} [Field k]

/-- An ideal `Q` of `R` is **vexing** at `ℓ` for a residual representation `ρbar : G →* GL₂(k)`
if `ℓ ≡ -1` modulo the characteristic of `k` (that is, `(ℓ : k) = -1`), `ρbar` is absolutely
irreducible on the decomposition group of `Q` (the stabilizer of `Q`), and absolutely reducible on
the inertia group of `Q`. The predicate encodes neither primality of `Q` nor that `Q` lies over
`(ℓ)`; its uses (such as `MonoidHom.IsMinimalLift`) assume both as separate hypotheses. -/
def IsVexingAt (ρbar : G →* GL (Fin 2) k) (ℓ : ℕ) (Q : Ideal R) : Prop :=
  (ℓ : k) = -1 ∧ ¬ρbar.HasAbsoluteInvariantLineOn (MulAction.stabilizer G Q) ∧
    ρbar.HasAbsoluteInvariantLineOn (Q.inertia G)

variable {ρbar : G →* GL (Fin 2) k} {ℓ : ℕ} {Q : Ideal R}

/-- A prime is vexing exactly when `(ℓ : k) = -1`, the decomposition action is absolutely
irreducible and the inertia action is absolutely reducible. -/
theorem isVexingAt_iff : ρbar.IsVexingAt ℓ Q ↔ (ℓ : k) = -1 ∧
    ¬ρbar.HasAbsoluteInvariantLineOn (MulAction.stabilizer G Q) ∧
      ρbar.HasAbsoluteInvariantLineOn (Q.inertia G) :=
  Iff.rfl

/-- **The congruence `ℓ ≡ -1 mod p`.** In characteristic `p`, a prime is vexing exactly when `p`
divides `ℓ + 1`, the decomposition action is absolutely irreducible and the inertia action is
absolutely reducible. -/
theorem isVexingAt_iff_dvd (p : ℕ) [CharP k p] :
    ρbar.IsVexingAt ℓ Q ↔ p ∣ ℓ + 1 ∧
      ¬ρbar.HasAbsoluteInvariantLineOn (MulAction.stabilizer G Q) ∧
        ρbar.HasAbsoluteInvariantLineOn (Q.inertia G) := by
  rw [IsVexingAt, ← CharP.cast_eq_zero_iff k p, Nat.cast_add_one, add_eq_zero_iff_eq_neg]

/-- **Conjugate primes.** Whether a prime is vexing does not depend on the prime in its orbit: the
decomposition and inertia groups of `σ • Q` are the conjugates of those of `Q`. -/
@[simp]
theorem isVexingAt_smul_iff (σ : G) : ρbar.IsVexingAt ℓ (σ • Q) ↔ ρbar.IsVexingAt ℓ Q := by
  rw [IsVexingAt, IsVexingAt, hasAbsoluteInvariantLineOn_stabilizer_smul_iff,
    hasAbsoluteInvariantLineOn_inertia_smul_iff]

/-- **Conjugating the representation.** Whether a prime is vexing for `ρbar` is unchanged by
conjugating `ρbar` by an invertible matrix. -/
@[simp]
theorem isVexingAt_conj_iff (M : GL (Fin 2) k) :
    ((MulAut.conj M : GL (Fin 2) k →* GL (Fin 2) k).comp ρbar).IsVexingAt ℓ Q ↔
      ρbar.IsVexingAt ℓ Q := by
  simp only [IsVexingAt, hasAbsoluteInvariantLineOn_conj_iff]

end Vexing

section MinimalLift

variable {A k : Type*} [CommRing A] [IsLocalRing A] [Field k]

variable (R) in
/-- A lift `ρ : G →* GL₂(A)` of the residual representation `ρbar : G →* GL₂(k)`, through the
identification `e` of the residue field of the local ring `A` with `k`, is **minimal**
(Calegari–Geraghty, Definition 3.1, with no auxiliary primes) if

* `ρ` reduces to `ρbar` through `e`;
* every determinant value of `ρ` is a `(|k| - 1)`-st root of unity (a condition meant for finite
  `k`; for infinite `k` the exponent `Nat.card k - 1` is `0`);
* `ρ` is unramified at every prime number at which `ρbar` is;
* at each prime `Q` above a prime number at which `ρbar` ramifies: if `Q` is vexing for `ρbar`,
  then reduction is injective on the inertial image `ρ(I_Q)`; if `ρbar` is absolutely reducible
  on the decomposition group of `Q`, then the inertia invariants of `ρ` at `Q` are a free
  `A`-module of rank one with a complement in `A²`. -/
structure IsMinimalLift (ρ : G →* GL (Fin 2) A) (e : ResidueField A ≃+* k)
    (ρbar : G →* GL (Fin 2) k) : Prop where
  /-- The lift reduces to the residual representation through `e`. -/
  map_comp : (GeneralLinearGroup.map ((e : ResidueField A →+* k).comp (residue A))).comp ρ = ρbar
  /-- Every determinant value is a `(|k| - 1)`-st root of unity. -/
  det_pow_card_sub_one_eq_one (g : G) : GeneralLinearGroup.det (ρ g) ^ (Nat.card k - 1) = 1
  /-- The lift is unramified wherever the residual representation is. -/
  isUnramifiedAt {ℓ : ℕ} (hℓ : ℓ.Prime) : ρbar.IsUnramifiedAt R ℓ → ρ.IsUnramifiedAt R ℓ
  /-- At a vexing prime above a residually ramified prime, reduction is injective on the inertial
  image. -/
  injOn_image_inertia {ℓ : ℕ} (hℓ : ℓ.Prime) (hram : ¬ρbar.IsUnramifiedAt R ℓ) (Q : Ideal R)
    (hQ : Q.IsPrime) (hQℓ : Q.LiesOver (Ideal.span {(ℓ : ℤ)})) (hvex : ρbar.IsVexingAt ℓ Q) :
    Set.InjOn (GeneralLinearGroup.map ((e : ResidueField A →+* k).comp (residue A)))
      (ρ '' (Q.inertia G : Set G))
  /-- At a prime above a residually ramified prime with absolutely reducible residual
  decomposition action, the inertia invariants are free of rank one. -/
  nonempty_linearEquiv_inertiaInvariants {ℓ : ℕ} (hℓ : ℓ.Prime) (hram : ¬ρbar.IsUnramifiedAt R ℓ)
    (Q : Ideal R) (hQ : Q.IsPrime) (hQℓ : Q.LiesOver (Ideal.span {(ℓ : ℤ)}))
    (hred : ρbar.HasAbsoluteInvariantLineOn (MulAction.stabilizer G Q)) :
    Nonempty (A ≃ₗ[A] ρ.inertiaInvariants Q)
  /-- At a prime above a residually ramified prime with absolutely reducible residual
  decomposition action, the inertia invariants have a complement in `A²`. -/
  exists_isCompl_inertiaInvariants {ℓ : ℕ} (hℓ : ℓ.Prime) (hram : ¬ρbar.IsUnramifiedAt R ℓ)
    (Q : Ideal R) (hQ : Q.IsPrime) (hQℓ : Q.LiesOver (Ideal.span {(ℓ : ℤ)}))
    (hred : ρbar.HasAbsoluteInvariantLineOn (MulAction.stabilizer G Q)) :
    ∃ C : Submodule A (Fin 2 → A), IsCompl (ρ.inertiaInvariants Q) C

variable {ρ : G →* GL (Fin 2) A} {e : ResidueField A ≃+* k} {ρbar : G →* GL (Fin 2) k}

/-- A minimal lift reduces to the residual representation at every element. -/
theorem IsMinimalLift.map_apply (h : ρ.IsMinimalLift R e ρbar) (g : G) :
    GeneralLinearGroup.map ((e : ResidueField A →+* k).comp (residue A)) (ρ g) = ρbar g :=
  DFunLike.congr_fun h.map_comp g

/-- **Inertial images at vexing primes.** At a vexing prime above a prime number at which `ρbar`
ramifies, reduction is a bijection from the inertial image `ρ(I_Q)` of a minimal lift onto the
residual inertial image `ρbar(I_Q)`. -/
theorem IsMinimalLift.bijOn_image_inertia (h : ρ.IsMinimalLift R e ρbar) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hram : ¬ρbar.IsUnramifiedAt R ℓ) (Q : Ideal R) (hQ : Q.IsPrime)
    (hQℓ : Q.LiesOver (Ideal.span {(ℓ : ℤ)})) (hvex : ρbar.IsVexingAt ℓ Q) :
    Set.BijOn (GeneralLinearGroup.map ((e : ResidueField A →+* k).comp (residue A)))
      (ρ '' (Q.inertia G : Set G)) (ρbar '' (Q.inertia G : Set G)) := by
  refine ⟨?_, h.injOn_image_inertia hℓ hram Q hQ hQℓ hvex, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hg, (h.map_apply g).symm⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨ρ g, ⟨g, hg, rfl⟩, h.map_apply g⟩

/-- **Conjugating a minimal lift.** For an invertible matrix `M` over `A` with reduction `Mbar`,
if `ρ` is a minimal lift of `ρbar` then `M ρ M⁻¹` is a minimal lift of `Mbar ρbar Mbar⁻¹`. Its
inertia invariants are the image under `M` of those of `ρ` (`MonoidHom.inertiaInvariants_conj`), and
the complement moves with them. -/
theorem IsMinimalLift.conj (h : ρ.IsMinimalLift R e ρbar) (M : GL (Fin 2) A) :
    ((MulAut.conj M : GL (Fin 2) A →* GL (Fin 2) A).comp ρ).IsMinimalLift R e
      ((MulAut.conj (GeneralLinearGroup.map ((e : ResidueField A →+* k).comp (residue A)) M) :
        GL (Fin 2) k →* GL (Fin 2) k).comp ρbar) := by
  set f := GeneralLinearGroup.map (n := Fin 2) ((e : ResidueField A →+* k).comp (residue A))
  have hf (g : GL (Fin 2) A) : f (MulAut.conj M g) = MulAut.conj (f M) (f g) := by simp
  set L : (Fin 2 → A) ≃ₗ[A] Fin 2 → A := (GeneralLinearGroup.toLin M).toLinearEquiv
  have hL : (L : (Fin 2 → A) →ₗ[A] Fin 2 → A) = mulVecLin (M : Matrix (Fin 2) (Fin 2) A) :=
    LinearMap.ext fun v ↦ by simp [L]
  refine ⟨?_, fun g ↦ ?_, fun hℓ hun ↦ ?_, fun hℓ hram Q hQ hQℓ hvex ↦ ?_,
    fun hℓ hram Q hQ hQℓ hred ↦ ?_, fun hℓ hram Q hQ hQℓ hred ↦ ?_⟩
  · ext g : 1
    exact (hf (ρ g)).trans (congrArg (MulAut.conj (f M)) (h.map_apply g))
  · simpa using h.det_pow_card_sub_one_eq_one g
  · exact (isUnramifiedAt_conj_iff M).2 (h.isUnramifiedAt hℓ ((isUnramifiedAt_conj_iff _).1 hun))
  · rw [isUnramifiedAt_conj_iff] at hram
    rw [isVexingAt_conj_iff] at hvex
    rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ hgg'
    exact congrArg (MulAut.conj M) (h.injOn_image_inertia hℓ hram Q hQ hQℓ hvex ⟨g, hg, rfl⟩
      ⟨g', hg', rfl⟩ ((MulAut.conj (f M)).injective
        ((hf (ρ g)).symm.trans (hgg'.trans (hf (ρ g'))))))
  · rw [isUnramifiedAt_conj_iff] at hram
    rw [hasAbsoluteInvariantLineOn_conj_iff] at hred
    obtain ⟨φ⟩ := h.nonempty_linearEquiv_inertiaInvariants hℓ hram Q hQ hQℓ hred
    rw [inertiaInvariants_conj, ← hL]
    exact ⟨φ.trans (Submodule.equivMapOfInjective _ L.injective _)⟩
  · rw [isUnramifiedAt_conj_iff] at hram
    rw [hasAbsoluteInvariantLineOn_conj_iff] at hred
    obtain ⟨C, hC⟩ := h.exists_isCompl_inertiaInvariants hℓ hram Q hQ hQℓ hred
    rw [inertiaInvariants_conj, ← hL]
    exact ⟨_, Submodule.isCompl_map L hC⟩

/-- **Change of basis preserves minimality.** For an invertible matrix `M` over `A` with reduction
`Mbar`, the conjugate `M ρ M⁻¹` is a minimal lift of `Mbar ρbar Mbar⁻¹` exactly when `ρ` is a
minimal lift of `ρbar`. -/
theorem isMinimalLift_conj_iff (M : GL (Fin 2) A) :
    ((MulAut.conj M : GL (Fin 2) A →* GL (Fin 2) A).comp ρ).IsMinimalLift R e
      ((MulAut.conj (GeneralLinearGroup.map ((e : ResidueField A →+* k).comp (residue A)) M) :
        GL (Fin 2) k →* GL (Fin 2) k).comp ρbar) ↔ ρ.IsMinimalLift R e ρbar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj M⟩
  convert h.conj M⁻¹ <;> ext g : 1 <;> simp [mul_assoc]

/-- **Strict equivalence preserves minimality.** For an invertible matrix `M` reducing to the
identity, the conjugate of `ρ` by `M` is a minimal lift of `ρbar` exactly when `ρ` is. -/
theorem isMinimalLift_conj_iff_of_map_eq_one {M : GL (Fin 2) A}
    (hM : GeneralLinearGroup.map ((e : ResidueField A →+* k).comp (residue A)) M = 1) :
    ((MulAut.conj M : GL (Fin 2) A →* GL (Fin 2) A).comp ρ).IsMinimalLift R e ρbar ↔
      ρ.IsMinimalLift R e ρbar := by
  rw [← isMinimalLift_conj_iff (ρ := ρ) M, hM, map_one, MulAut.one_def,
    MulEquiv.toMonoidHom_refl, MonoidHom.id_comp]

/-- **Minimal lifts over a field.** Let `K` be a field whose residue field is identified with `k`
by `e`, and `ρ : G →* GL₂(K)` a lift of `ρbar`. Then `ρ` is a minimal lift of `ρbar` exactly when,
at each prime `Q` above a prime number at which `ρbar` ramifies and with absolutely reducible
decomposition action, the inertia invariants of `ρ` are a line. All other conditions hold
automatically: reduction is injective, and `K` has as many elements as `k`, so its units are
`(|k| - 1)`-st roots of unity. For `K = k`, with `e` inverse to the residue map, this decides when
`ρbar` is a minimal lift of itself. -/
theorem isMinimalLift_iff_of_field {K : Type*} [Field K] {ρ : G →* GL (Fin 2) K}
    {e : ResidueField K ≃+* k}
    (hmap : (GeneralLinearGroup.map ((e : ResidueField K →+* k).comp (residue K))).comp ρ = ρbar) :
    ρ.IsMinimalLift R e ρbar ↔ ∀ ℓ : ℕ, ℓ.Prime → ¬ρbar.IsUnramifiedAt R ℓ → ∀ Q : Ideal R,
      Q.IsPrime → Q.LiesOver (Ideal.span {(ℓ : ℤ)}) →
        ρbar.HasAbsoluteInvariantLineOn (MulAction.stabilizer G Q) →
          Module.finrank K (ρ.inertiaInvariants Q) = 1 := by
  set f := (e : ResidueField K →+* k).comp (residue K)
  have hinj : Function.Injective (GeneralLinearGroup.map (n := Fin 2) f) :=
    Matrix.GeneralLinearGroup.map_injective f.injective
  refine ⟨fun h ℓ hℓ hram Q hQ hQℓ hred ↦ ?_, fun hdim ↦ ⟨hmap, fun g ↦ ?_, fun _ hun ↦ ?_,
    fun _ _ _ _ _ _ ↦ hinj.injOn, fun hℓ hram Q hQ hQℓ hred ↦ ?_,
    fun _ _ _ _ _ _ ↦ Submodule.exists_isCompl _⟩⟩
  · obtain ⟨φ⟩ := h.nonempty_linearEquiv_inertiaInvariants hℓ hram Q hQ hQℓ hred
    rw [← φ.finrank_eq, Module.finrank_self]
  · have hcard : Nat.card k = Nat.card K := Nat.card_congr
      (Equiv.ofBijective f ⟨f.injective, e.surjective.comp residue_surjective⟩).symm
    rw [hcard, ← Nat.card_units]
    exact pow_card_eq_one'
  · rw [← isUnramifiedAt_comp_iff_of_injective hinj, hmap]
    exact hun
  · exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (by rw [Module.finrank_self, hdim _ hℓ hram Q hQ hQℓ hred])

end MinimalLift

section Teichmuller

variable {A k : Type*} [CommRing A] [HenselianLocalRing A] [Finite (ResidueField A)] [Field k]
  {e : ResidueField A ≃+* k}

/-- **The determinant is the Teichmüller lift.** Let `A` be a Henselian local ring with finite
residue field and `ρ : G →* GL_n(A)` a lift of `ρbar : G →* GL_n(k)` through `e`. Then `det ρ` is
the Teichmüller lift of the residual determinant `det ρbar`, read in the residue field of `A`
through `e`, exactly when the determinant values of `ρ` are `(|k| - 1)`-st roots of unity. -/
theorem _root_.TauCeti.det_comp_eq_teichmullerCharacter_iff {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : G →* GL n A} {ρbar : G →* GL n k}
    (hmap : (GeneralLinearGroup.map ((e : ResidueField A →+* k).comp (residue A))).comp ρ = ρbar) :
    GeneralLinearGroup.det.comp ρ = TauCeti.teichmullerCharacter A
        ((Units.map (e.symm : k →* ResidueField A)).comp (GeneralLinearGroup.det.comp ρbar)) ↔
      ∀ g, GeneralLinearGroup.det (ρ g) ^ (Nat.card k - 1) = 1 := by
  rw [TauCeti.eq_teichmullerCharacter_iff, Nat.card_congr e.toEquiv]
  exact and_iff_left <| MonoidHom.ext fun g ↦ Units.ext <| by
    simp [← hmap, GeneralLinearGroup.map_det]

/-- **The determinant of a minimal lift is the Teichmüller lift** of the residual determinant,
over a Henselian local ring with finite residue field. -/
theorem IsMinimalLift.det_comp_eq_teichmullerCharacter {ρ : G →* GL (Fin 2) A}
    {ρbar : G →* GL (Fin 2) k} (h : ρ.IsMinimalLift R e ρbar) :
    GeneralLinearGroup.det.comp ρ = TauCeti.teichmullerCharacter A
      ((Units.map (e.symm : k →* ResidueField A)).comp (GeneralLinearGroup.det.comp ρbar)) :=
  (TauCeti.det_comp_eq_teichmullerCharacter_iff h.map_comp).2 h.det_pow_card_sub_one_eq_one

end Teichmuller

end MonoidHom
