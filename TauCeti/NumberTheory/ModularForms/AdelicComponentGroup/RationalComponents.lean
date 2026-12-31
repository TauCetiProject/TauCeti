/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.PrincipalLevel
public import TauCeti.NumberTheory.ModularForms.SlashActionRat
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# The double cosets `GL₂(ℚ)\GL₂(𝔸_f)/U`

For an open subgroup `U` of `GL₂(𝔸_f)`, the double cosets `GL₂(ℚ)^+\GL₂(𝔸_f)/U`
(`TauCeti.AdelicExamples.GL2.Components`) index the components of `GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U`. This
file treats the double cosets `GL₂(ℚ)\GL₂(𝔸_f)/U` of the whole group `GL₂(ℚ)`, which index the
components of `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U`.

The rational matrices of negative determinant are the products of `diag(-1, 1)` with those of
positive determinant, so a double coset of `GL₂(ℚ)` is the union of the double cosets of `g` and of
`diag(-1, 1) g` for `GL₂(ℚ)^+`. On determinants this divides by the sign: there is a bijection

`GL₂(ℚ)\GL₂(𝔸_f)/U ≃ 𝔸_f^×/ℚ^× det U`,

and at principal level `K(N)` the double cosets are indexed by `(ℤ/N)^×/{±1}`.

## Main definitions

* `TauCeti.AdelicExamples.GL2.glRat`: the subgroup `GL₂(ℚ)` of `GL₂(𝔸_f)`.
* `TauCeti.AdelicExamples.GL2.RationalComponents U`: the double cosets `GL₂(ℚ)\GL₂(𝔸_f)/U`.
* `TauCeti.AdelicExamples.GL2.rationalComponentsEquiv`: the bijection
  `GL₂(ℚ)\GL₂(𝔸_f)/U ≃ 𝔸_f^×/ℚ^× det U` induced by the determinant, for open `U`.
* `TauCeti.AdelicExamples.GL2.rationalComponentsPrincipalLevelEquiv N`: the bijection
  `GL₂(ℚ)\GL₂(𝔸_f)/K(N) ≃ (ℤ/N)^×/{±1}`.

## Main results

* `TauCeti.AdelicExamples.GL2.mk_glRat_eq_mk_iff`: double cosets of `GL₂(ℚ)` in terms of double
  cosets of `GL₂(ℚ)^+`.
* `TauCeti.AdelicExamples.GL2.mk_glRat_eq_mk_iff_det`: two elements lie in the same double coset
  exactly when their determinants agree modulo `ℚ^× det U`.
* `TauCeti.AdelicExamples.GL2.componentsPrincipalLevelEquiv_ratJ_mul`: left multiplication by
  `diag(-1, 1)` acts on `GL₂(ℚ)^+\GL₂(𝔸_f)/K(N) ≃ (ℤ/N)^×` by the sign.
* `TauCeti.AdelicExamples.GL2.card_rationalComponents_principalLevel_mul_two`: for `N ≥ 3` there
  are `φ(N)/2` double cosets of `GL₂(ℚ)` at principal level `N`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57, and Theorem 5.17, pp. 59–61.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open TauCeti.UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti

namespace AdelicExamples.GL2

/-! ### Double cosets of `GL₂(ℚ)` and of `GL₂(ℚ)^+` -/

/-- The group `GL₂(ℚ)`, embedded diagonally in `GL₂(𝔸_f)`. -/
def glRat : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :=
  (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))).range

/-- An element of `GL₂(𝔸_f)` lies in `glRat` exactly when it is the diagonal image of a rational
matrix. -/
@[simp]
theorem mem_glRat_iff {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    g ∈ glRat ↔
      ∃ q : GL (Fin 2) ℚ, GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q = g :=
  MonoidHom.mem_range

/-- `GL₂(ℚ)^+` is contained in `GL₂(ℚ)`. -/
theorem glPosRat_le_glRat : glPosRat ≤ glRat := fun _ hg ↦
  let ⟨q, _, hq⟩ := mem_glPosRat_iff.1 hg
  mem_glRat_iff.2 ⟨q, hq⟩

/-- The double cosets `GL₂(ℚ)\GL₂(𝔸_f)/U`. -/
abbrev RationalComponents (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) : Type :=
  DoubleCoset.Quotient (glRat : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) U

variable {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}

/-- **The double cosets of `GL₂(ℚ)`** are the unions of two double cosets of `GL₂(ℚ)^+`, possibly
equal: `g` and `h` have the same class in `GL₂(ℚ)\GL₂(𝔸_f)/U` exactly when `h` has the class of `g`
or that of `diag(-1, 1) g` in `GL₂(ℚ)^+\GL₂(𝔸_f)/U`. -/
theorem mk_glRat_eq_mk_iff {g h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    DoubleCoset.mk glRat U g = DoubleCoset.mk glRat U h ↔
      DoubleCoset.mk glPosRat U g = DoubleCoset.mk glPosRat U h ∨
        DoubleCoset.mk glPosRat U
            (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ * g) =
          DoubleCoset.mk glPosRat U h := by
  simp only [DoubleCoset.eq, mem_glRat_iff, mem_glPosRat_iff]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, u, hu, rfl⟩
    rcases q.det.ne_zero.lt_or_gt with hq | hq
    · refine .inr ⟨_, ⟨q * ratJ, ?_, rfl⟩, u, hu, ?_⟩
      · rw [mem_glpos, map_mul, Units.val_mul, GeneralLinearGroup.val_det_apply ratJ, det_ratJ]
        linarith
      · rw [← mul_assoc, ← map_mul, mul_assoc q, ratJ_mul_ratJ, mul_one]
    · exact .inl ⟨_, ⟨q, (mem_glpos _).2 hq, rfl⟩, u, hu, rfl⟩
  · rintro (⟨_, ⟨q, -, rfl⟩, u, hu, rfl⟩ | ⟨_, ⟨q, -, rfl⟩, u, hu, rfl⟩)
    · exact ⟨_, ⟨q, rfl⟩, u, hu, rfl⟩
    · exact ⟨_, ⟨q * ratJ, rfl⟩, u, hu, by rw [map_mul, mul_assoc _ _ g]⟩

/-- The determinant of `diag(-1, 1)` in `GL₂(𝔸_f)` is the image of `-1`. -/
private theorem det_map_ratJ :
    GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ) =
      unitEmbedding ℤ ℚ (-1) :=
  (GeneralLinearGroup.map_det _ _).trans <| congrArg (unitEmbedding ℤ ℚ) <| Units.ext <| by
    rw [GeneralLinearGroup.val_det_apply, det_ratJ, Units.val_neg, Units.val_one]

/-! ### Classification by the determinant -/

/-- **The determinant classifies the double cosets of `GL₂(ℚ)`.** For open `U`, two elements of
`GL₂(𝔸_f)` lie in the same double coset of `GL₂(ℚ)` and `U` exactly when their determinants agree
modulo `ℚ^× det U`. -/
theorem mk_glRat_eq_mk_iff_det (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    {g h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    DoubleCoset.mk glRat U g = DoubleCoset.mk glRat U h ↔
      (GeneralLinearGroup.det g)⁻¹ * GeneralLinearGroup.det h ∈
        (unitEmbedding ℤ ℚ).range ⊔ U.map GeneralLinearGroup.det := by
  have hle : ideleRatPos ≤ (unitEmbedding ℤ ℚ).range := fun _ hx ↦
    let ⟨q, _, hq⟩ := mem_ideleRatPos_iff.1 hx
    ⟨q, hq⟩
  have hJ : (GeneralLinearGroup.det
      (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ * g))⁻¹ *
        GeneralLinearGroup.det h =
      unitEmbedding ℤ ℚ (-1) * ((GeneralLinearGroup.det g)⁻¹ * GeneralLinearGroup.det h) := by
    rw [map_mul, det_map_ratJ, _root_.mul_inv, ← map_inv, inv_neg_one, mul_assoc]
  rw [mk_glRat_eq_mk_iff, mk_eq_mk_iff_det hU, mk_eq_mk_iff_det hU, hJ]
  constructor
  · rintro (hgh | hgh)
    · exact sup_le_sup_right hle _ hgh
    · exact (Subgroup.mul_mem_cancel_left _
        (Subgroup.mem_sup_left (MonoidHom.mem_range.2 ⟨-1, rfl⟩))).1 (sup_le_sup_right hle _ hgh)
  · intro hgh
    obtain ⟨_, ⟨q, rfl⟩, d, hd, hqd⟩ := Subgroup.mem_sup.1 hgh
    rw [← hqd]
    rcases q.ne_zero.lt_or_gt with hq | hq
    · refine .inr ?_
      rw [← mul_assoc, ← map_mul]
      exact Subgroup.mul_mem_sup (mem_ideleRatPos_iff.2 ⟨_, by simpa using hq, rfl⟩) hd
    · exact .inl (Subgroup.mul_mem_sup (mem_ideleRatPos_iff.2 ⟨q, hq, rfl⟩) hd)

/-- **The double cosets of `GL₂(ℚ)` are indexed by the ideles modulo `ℚ^× det U`.** For an open
subgroup `U` of `GL₂(𝔸_f)` the determinant induces a bijection from the double cosets
`GL₂(ℚ)\GL₂(𝔸_f)/U` to `𝔸_f^×/ℚ^× det U`. -/
def rationalComponentsEquiv (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    RationalComponents U ≃ (FiniteAdeleRing ℤ ℚ)ˣ ⧸
      ((unitEmbedding ℤ ℚ).range ⊔ U.map GeneralLinearGroup.det) :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ (GeneralLinearGroup.det g : _ ⧸ ((unitEmbedding ℤ ℚ).range ⊔ U.map _)))
      fun _ _ h ↦ QuotientGroup.eq.2 ((mk_glRat_eq_mk_iff_det hU).1 (DoubleCoset.eq''.2 h))) <| by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      exact (mk_glRat_eq_mk_iff_det hU).2 (QuotientGroup.eq.1 hgh)
    · rintro ⟨x⟩
      obtain ⟨g, rfl⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) x
      exact ⟨DoubleCoset.mk glRat U g, rfl⟩

/-- The bijection `rationalComponentsEquiv` sends the double coset of `g` to the class of
`det g`. -/
@[simp]
theorem rationalComponentsEquiv_mk (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    rationalComponentsEquiv hU (DoubleCoset.mk glRat U g) = (GeneralLinearGroup.det g : _ ⧸ _) :=
  (rfl)

/-! ### Principal level -/

section PrincipalLevel

variable (N : ℕ) [NeZero N]

/-- **Left multiplication by `diag(-1, 1)` changes the sign of the index.** If the component of `g`
at principal level `N` is indexed by `a ∈ (ℤ/N)^×`, then that of `diag(-1, 1) g` is indexed
by `-a`. -/
theorem componentsPrincipalLevelEquiv_ratJ_mul (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    componentsPrincipalLevelEquiv N (DoubleCoset.mk glPosRat _
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ * g)) =
      -componentsPrincipalLevelEquiv N (DoubleCoset.mk glPosRat _ g) := by
  have hU := isOpen_principalLevel (R := ℤ) ℚ (Fin 2)
    (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))
  -- Replace `g` by an element of `GL₂(Ô)`; only the determinants matter.
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_mem_range_integralGL_mk_eq N (DoubleCoset.mk glPosRat _ g)
  have hkJ : DoubleCoset.mk glPosRat (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}))
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ *
          integralGL ℚ (Fin 2) k) =
      DoubleCoset.mk glPosRat _
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ * g) := by
    rw [mk_eq_mk_iff_det hU] at hk ⊢
    simpa only [map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hk
  have hdet : GeneralLinearGroup.det (integralGL ℚ (Fin 2) k) =
      Units.map ((integralAdeles ℤ ℚ).val.toRingHom : integralAdeles ℤ ℚ →* _)
        (GeneralLinearGroup.det k) := by
    rw [integralGL_def]
    exact GeneralLinearGroup.map_det _ _
  rw [← hk, ← hkJ, componentsPrincipalLevelEquiv_mk N hdet,
    componentsPrincipalLevelEquiv_mk N (ε := -GeneralLinearGroup.det k)]
  · ext
    simp
  · rw [map_mul, hdet, det_map_ratJ]
    ext
    simp

/-- **The double cosets of `GL₂(ℚ)` at principal level `N` are indexed by `(ℤ/N)^×/{±1}`.** The
bijection sends the double coset of `g` to the class of `ε` modulo `N` when `det g = ε ∈ Ôˣ`; see
`rationalComponentsPrincipalLevelEquiv_mk_of_det_eq`. -/
def rationalComponentsPrincipalLevelEquiv :
    RationalComponents (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) ≃
      (ZMod N)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod N)ˣ) :=
  have key (g h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
      DoubleCoset.mk glRat (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) g =
          DoubleCoset.mk glRat _ h ↔
        (componentsPrincipalLevelEquiv N (DoubleCoset.mk glPosRat _ g) :
            (ZMod N)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod N)ˣ)) =
          componentsPrincipalLevelEquiv N (DoubleCoset.mk glPosRat _ h) := by
    rw [mk_glRat_eq_mk_iff, QuotientGroup.eq, Subgroup.mem_zpowers_neg_one_iff, inv_mul_eq_one,
      inv_mul_eq_iff_eq_mul, mul_neg_one, ← (componentsPrincipalLevelEquiv N).apply_eq_iff_eq,
      ← (componentsPrincipalLevelEquiv N).apply_eq_iff_eq, componentsPrincipalLevelEquiv_ratJ_mul]
    exact or_congr_right eq_comm
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ (componentsPrincipalLevelEquiv N (DoubleCoset.mk glPosRat _ g) :
        (ZMod N)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod N)ˣ)))
      fun _ _ h ↦ (key _ _).1 (DoubleCoset.eq''.2 h)) <| by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      exact (key g h).2 hgh
    · rintro ⟨a⟩
      obtain ⟨⟨g⟩, rfl⟩ := (componentsPrincipalLevelEquiv N).surjective a
      exact ⟨DoubleCoset.mk glRat _ g, rfl⟩

/-- The index in `(ℤ/N)^×/{±1}` of the double coset of `g` for `GL₂(ℚ)` is the class of its index in
`(ℤ/N)^×` for `GL₂(ℚ)^+`. -/
@[simp]
theorem rationalComponentsPrincipalLevelEquiv_mk (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    rationalComponentsPrincipalLevelEquiv N (DoubleCoset.mk glRat _ g) =
      (componentsPrincipalLevelEquiv N (DoubleCoset.mk glPosRat _ g) : _ ⧸ _) :=
  (rfl)

/-- If `det g` is the image of `ε ∈ Ôˣ`, then the double coset of `g` for `GL₂(ℚ)` at principal
level `N` is indexed by the class of `ε` in `(ℤ/N)^×/{±1}`. -/
theorem rationalComponentsPrincipalLevelEquiv_mk_of_det_eq
    {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} {ε : (integralAdeles ℤ ℚ)ˣ}
    (h : GeneralLinearGroup.det g =
      Units.map ((integralAdeles ℤ ℚ).val.toRingHom : integralAdeles ℤ ℚ →* _) ε) :
    rationalComponentsPrincipalLevelEquiv N (DoubleCoset.mk glRat _ g) =
      (Units.map (integralAdelesToZMod N : integralAdeles ℤ ℚ →* ZMod N) ε : _ ⧸ _) := by
  rw [rationalComponentsPrincipalLevelEquiv_mk, componentsPrincipalLevelEquiv_mk N h]

/-- For `N ≥ 3` there are `φ(N)/2` double cosets of `GL₂(ℚ)` at principal level `N`, half as many as
for `GL₂(ℚ)^+`. -/
theorem card_rationalComponents_principalLevel_mul_two (hN : 2 < N) :
    Nat.card (RationalComponents (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}))) * 2 =
      N.totient := by
  have : Fact (1 < N) := ⟨one_lt_two.trans hN⟩
  have h : orderOf (-1 : (ZMod N)ˣ) = 2 := by
    rw [← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, ZMod.ringChar_zmod_n,
      ite_eq_right hN.ne']
  rw [Nat.card_congr (rationalComponentsPrincipalLevelEquiv N), ← h, ← Nat.card_zpowers,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

end PrincipalLevel

end AdelicExamples.GL2

end TauCeti
