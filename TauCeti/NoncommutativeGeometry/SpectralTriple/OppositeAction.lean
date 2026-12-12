/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.SpectralTriple.RealStructure

/-!
# The opposite action of a real structure, order zero and first order

A real structure `J` of KO-dimension `n` on a spectral triple `(A, H, D)` turns the representation
`π` into a right action: the *opposite action* `b° = J π(b⋆) J⁻¹` is a unital `⋆`-representation
of the opposite algebra `Aᵐᵒᵖ`, so `(bc)° = c° b°`
(`LinearIsometryEquiv.oppositeRep`, applied to `J` and `π`). It preserves the domain of `D`, and
from `JD = ε′(n) DJ` its commutator with `D` is the bounded operator

`[D, b°] = ε′(n) J [D, π(b⋆)] J⁻¹`

(`SpectralTriple.RealStructure.oppositeCommutator`,
`SpectralTriple.RealStructure.sylvesterEquation_oppositeRep`). These right-hand domain and
bounded-commutator identities are the analytic input that, together with the order-zero
condition, lets `D` define an unbounded Kasparov bimodule over `A ⊗ Aᵐᵒᵖ`.

The two conditions linking `J` with the left action are

* the **order-zero condition** `[π(a), b°] = 0` (`SpectralTriple.RealStructure.OrderZero`), and
* the **first-order condition** `[[D, π(a)], b°] = 0` (`SpectralTriple.RealStructure.FirstOrder`),

for all `a` and `b` (`SpectralTriple.RealStructure.orderZero_iff`,
`SpectralTriple.RealStructure.firstOrder_iff`). Conjugating by `J` exchanges the left and right
actions, so the first-order condition is equivalent to its mirror image `[π(a), [D, b°]] = 0`
(`SpectralTriple.RealStructure.firstOrder_iff_commute_oppositeCommutator`). Under the order-zero
condition every `a` with `a° = π(a)` acts centrally
(`SpectralTriple.RealStructure.OrderZero.commute`).

The opposite action, and with it both conditions, is carried along isomorphisms of spectral triples
(`SpectralTriple.RealStructure.oppositeRep_map`, `SpectralTriple.RealStructure.orderZero_map_iff`,
`SpectralTriple.RealStructure.firstOrder_map_iff`). In even KO-dimension the alternative real
structure `Jγ` has the same opposite action as `J`, with sign `+1`, because the grading commutes
with `π` (`EvenSpectralTriple.RealStructure.alternative_oppositeRep`).

## References

* A. Connes, *Noncommutative geometry and reality*, J. Math. Phys. 36 (1995), 6194–6231.
* A. Connes, *On the spectral characterization of manifolds*, J. Noncommut. Geom. 7 (2013), §2.
* L. Dąbrowski, G. Dossena, *Product of real spectral triples*, Int. J. Geom. Methods Mod. Phys.
  8 (2011), 1833–1848, §§2–5.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

variable {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace SpectralTriple.RealStructure

variable {S : SpectralTriple A H} {n : ZMod 8} (R : S.RealStructure n)

/-! ### The opposite action -/

/-- The opposite action `b° = J π(b⋆) J⁻¹` preserves the domain of `D`. -/
theorem oppositeRep_mem_domain (b : Aᵐᵒᵖ) {x : H} (hx : x ∈ S.operator.domain) :
    R.antiunitary.oppositeRep S.rep b x ∈ S.operator.domain := by
  rw [LinearIsometryEquiv.oppositeRep_apply_apply, R.antiunitary_mem_domain_iff, ← map_star]
  exact S.rep_mem_domain _ (R.antiunitary_symm_mem_domain hx)

/-- The bounded commutator `[D, b°] = -ε′(n) J [D, π(b)]⋆ J⁻¹` of the Dirac operator with the
opposite action, as a `ℂ`-linear map in `b : Aᵐᵒᵖ`; it equals `ε′(n) J [D, π(b⋆)] J⁻¹`
(`oppositeCommutator_eq`) and solves the Sylvester equation of `b°`
(`sylvesterEquation_oppositeRep`). -/
def oppositeCommutator : Aᵐᵒᵖ →ₗ[ℂ] (H →L[ℂ] H) where
  toFun b := -(koSignOperator n • R.antiunitary.conjOperator (star (S.commutator b.unop)))
  map_add' b c := by simp [smul_add, add_comm]
  map_smul' c b := by
    simp only [unop_smul, map_smul, star_smul, LinearIsometryEquiv.map_smulₛₗ, starRingEnd_apply,
      star_star, RingHom.id_apply, smul_comm (koSignOperator n) c, smul_neg]

/-- The defining formula `[D, b°] = -ε′(n) J [D, π(b)]⋆ J⁻¹`. -/
theorem oppositeCommutator_apply (b : Aᵐᵒᵖ) :
    R.oppositeCommutator b =
      -(koSignOperator n • R.antiunitary.conjOperator (star (S.commutator b.unop))) :=
  (rfl)

/-- `[D, b°] = ε′(n) J [D, π(b⋆)] J⁻¹`. -/
theorem oppositeCommutator_eq (b : Aᵐᵒᵖ) :
    R.oppositeCommutator b =
      koSignOperator n • R.antiunitary.conjOperator (S.commutator (star b.unop)) := by
  rw [oppositeCommutator_apply, S.commutator_star, map_neg, smul_neg]

/-- `J [D, π(a)] J⁻¹ = ε′(n) [D, (a⋆)°]`: conjugating by `J` turns the commutator of `D` with the
left action into the commutator with the right action. -/
theorem conjOperator_commutator (a : A) :
    R.antiunitary.conjOperator (S.commutator a) =
      koSignOperator n • R.oppositeCommutator (op (star a)) := by
  rw [oppositeCommutator_apply, unop_op, S.commutator_star, star_neg, star_star, map_neg]
  simp [smul_smul]

/-- Conjugating the opposite action by `J` gives back the left action of the adjoint:
`J b° J⁻¹ = π(b)⋆`. -/
@[simp]
theorem conjOperator_oppositeRep (b : Aᵐᵒᵖ) :
    R.antiunitary.conjOperator (R.antiunitary.oppositeRep S.rep b) = star (S.rep b.unop) := by
  rw [LinearIsometryEquiv.oppositeRep_apply, conjOperator_conjOperator]

/-- **The commutator of `D` with the opposite action.** `b°` maps the domain of `D` to itself
and `D b° - b° D = [D, b°]` there, with `[D, b°] = ε′(n) J [D, π(b⋆)] J⁻¹` bounded. -/
theorem sylvesterEquation_oppositeRep (b : Aᵐᵒᵖ) :
    LinearPMap.SylvesterEquation S.operator S.operator (R.antiunitary.oppositeRep S.rep b)
      (R.oppositeCommutator b) where
  mapsTo_domain x := R.oppositeRep_mem_domain b x.property
  equation x := by
    obtain ⟨x, hx⟩ := x
    have hy := R.antiunitary_symm_mem_domain hx
    have hz := S.rep_mem_domain (star b.unop) hy
    -- Write `b° x = J (π(b⋆) (J⁻¹ x))` and move `D` past `J`, `π(b⋆)` and `J⁻¹` in turn.
    have h₁ : (⟨R.antiunitary.oppositeRep S.rep b x, R.oppositeRep_mem_domain b hx⟩ :
        S.operator.domain) = ⟨R.antiunitary (S.rep (star b.unop) (R.antiunitary.symm x)),
          R.antiunitary_mem_domain hz⟩ :=
      Subtype.ext (by simp [map_star])
    rw [h₁, R.operator_antiunitary ⟨_, hz⟩, S.operator_rep_apply (star b.unop) ⟨_, hy⟩,
      R.operator_antiunitary_symm ⟨x, hx⟩, oppositeCommutator_eq]
    simp only [LinearIsometryEquiv.oppositeRep_apply_apply, FunLike.coe_smul,
      Pi.smul_apply, LinearIsometryEquiv.conjOperator_apply, map_add, map_zsmul_unit, smul_add,
      smul_smul, Int.units_mul_self, one_smul, map_star]
    abel

/-- Pointwise form of `sylvesterEquation_oppositeRep`: `D (b° x) = b° (D x) + [D, b°] x`. -/
theorem operator_oppositeRep_apply (b : Aᵐᵒᵖ) (x : S.operator.domain) :
    S.operator ⟨R.antiunitary.oppositeRep S.rep b x, R.oppositeRep_mem_domain b x.property⟩ =
      R.antiunitary.oppositeRep S.rep b (S.operator x) + R.oppositeCommutator b x :=
  eq_add_of_sub_eq' ((R.sylvesterEquation_oppositeRep b).equation x)

/-! ### The order-zero and first-order conditions -/

/-- The **order-zero condition** on a real structure: the opposite action commutes with the
representation, `[π(a), b°] = 0` for all `a : A` and `b : Aᵐᵒᵖ`. It makes `H` an `A`-bimodule. -/
def OrderZero : Prop :=
  ∀ (a : A) (b : Aᵐᵒᵖ), Commute (S.rep a) (R.antiunitary.oppositeRep S.rep b)

/-- The **first-order condition** on a real structure: the commutators of `D` with the
representation commute with the opposite action, `[[D, π(a)], b°] = 0` for all `a : A` and
`b : Aᵐᵒᵖ`. -/
def FirstOrder : Prop :=
  ∀ (a : A) (b : Aᵐᵒᵖ), Commute (S.commutator a) (R.antiunitary.oppositeRep S.rep b)

/-- The order-zero condition holds exactly when `[π(a), b°] = 0` for all `a : A` and `b : Aᵐᵒᵖ`. -/
theorem orderZero_iff :
    R.OrderZero ↔ ∀ (a : A) (b : Aᵐᵒᵖ), Commute (S.rep a) (R.antiunitary.oppositeRep S.rep b) :=
  Iff.rfl

/-- The first-order condition holds exactly when `[[D, π(a)], b°] = 0` for all `a : A` and
`b : Aᵐᵒᵖ`. -/
theorem firstOrder_iff :
    R.FirstOrder ↔
      ∀ (a : A) (b : Aᵐᵒᵖ), Commute (S.commutator a) (R.antiunitary.oppositeRep S.rep b) :=
  Iff.rfl

variable {R}

/-- Under the order-zero condition, an element `a` whose right action is its left action,
`a° = π(a)`, acts centrally: `π(a)` commutes with every `π(c)`. -/
theorem OrderZero.commute (h : R.OrderZero) {a : A}
    (ha : R.antiunitary.oppositeRep S.rep (op a) = S.rep a) (c : A) :
    Commute (S.rep a) (S.rep c) :=
  ha ▸ (h c (op a)).symm

variable (R)

/-- **The first-order condition is symmetric.** Conjugating by `J` exchanges the left and right
actions, so when the involution of `A` is onto (as it is for a `⋆`-ring), `[[D, π(a)], b°] = 0`
for all `a, b` exactly when `[π(a), [D, b°]] = 0` for all `a, b`. -/
theorem firstOrder_iff_commute_oppositeCommutator (hA : Function.Surjective (star : A → A)) :
    R.FirstOrder ↔ ∀ (a : A) (b : Aᵐᵒᵖ), Commute (S.rep a) (R.oppositeCommutator b) := by
  -- Conjugation by `J` turns the condition at `(a, b)` into the mirror condition at
  -- `(b⋆, a⋆)`.
  have key (a : A) (b : Aᵐᵒᵖ) :
      Commute (S.commutator a) (R.antiunitary.oppositeRep S.rep b) ↔
        Commute (S.rep (star b.unop)) (R.oppositeCommutator (op (star a))) := by
    rw [← R.antiunitary.commute_conjOperator_iff, conjOperator_commutator,
      conjOperator_oppositeRep, Commute.smul_left_iff, ← map_star]
    exact Commute.symm_iff
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ (key a b).2 (h _ _)⟩
  obtain ⟨c, hc⟩ := hA b.unop
  obtain ⟨d, rfl⟩ := hA a
  simpa [hc] using (key c (op d)).1 (h _ _)

/-! ### Transport along isomorphisms -/

section Map

variable {A₂ : Type*} [Semiring A₂] [Algebra ℂ A₂] [Star A₂]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {S₂ : SpectralTriple A₂ H₂}

/-- Conjugation by a transported antiunitary `U J U*` is conjugation by `J` transported by `U`. -/
theorem conjOperator_map_antiunitary (e : S.Iso S₂) (T : H →L[ℂ] H) :
    (R.map e).antiunitary.conjOperator (e.unitary.conjStarAlgEquiv T) =
      e.unitary.conjStarAlgEquiv (R.antiunitary.conjOperator T) := by
  ext x
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, map_zsmul_unit]

/-- The opposite action of a transported real structure is the transported opposite action:
`(φ b)° = U b° U*` for an isomorphism `(φ, U) : S → S₂`. -/
theorem oppositeRep_map (e : S.Iso S₂) (b : Aᵐᵒᵖ) :
    (R.map e).antiunitary.oppositeRep S₂.rep (op (e.starAlgEquiv b.unop)) =
      e.unitary.conjStarAlgEquiv (R.antiunitary.oppositeRep S.rep b) := by
  rw [LinearIsometryEquiv.oppositeRep_apply, LinearIsometryEquiv.oppositeRep_apply, unop_op,
    ← e.conjStarAlgEquiv_rep, ← map_star, conjOperator_map_antiunitary]

/-- The commutator of `D` with the opposite action of a transported real structure is the
transported commutator: `[D₂, (φ b)°] = U [D, b°] U*`. -/
theorem oppositeCommutator_map (e : S.Iso S₂) (b : Aᵐᵒᵖ) :
    (R.map e).oppositeCommutator (op (e.starAlgEquiv b.unop)) =
      e.unitary.conjStarAlgEquiv (R.oppositeCommutator b) := by
  rw [oppositeCommutator_apply, oppositeCommutator_apply, unop_op,
    ← e.conjStarAlgEquiv_commutator, ← map_star, conjOperator_map_antiunitary, map_neg,
    map_zsmul_unit]

/-- Every element of the opposite algebra of `A₂` is `op (φ b)` for some `b`. -/
private theorem surjective_op_starAlgEquiv_unop (e : S.Iso S₂) :
    Function.Surjective fun b : Aᵐᵒᵖ ↦ op (e.starAlgEquiv b.unop) :=
  fun b ↦ ⟨op (e.starAlgEquiv.symm b.unop), by simp⟩

/-- The order-zero condition is invariant under isomorphisms of spectral triples. -/
@[simp]
theorem orderZero_map_iff (e : S.Iso S₂) : (R.map e).OrderZero ↔ R.OrderZero :=
  (EquivLike.surjective e.starAlgEquiv).forall.trans <| forall_congr' fun a ↦
    (surjective_op_starAlgEquiv_unop e).forall.trans <| forall_congr' fun b ↦ by
      rw [R.oppositeRep_map e, ← e.conjStarAlgEquiv_rep,
        commute_map_iff (EquivLike.injective _)]

/-- The first-order condition is invariant under isomorphisms of spectral triples. -/
@[simp]
theorem firstOrder_map_iff (e : S.Iso S₂) : (R.map e).FirstOrder ↔ R.FirstOrder :=
  (EquivLike.surjective e.starAlgEquiv).forall.trans <| forall_congr' fun a ↦
    (surjective_op_starAlgEquiv_unop e).forall.trans <| forall_congr' fun b ↦ by
      rw [R.oppositeRep_map e, ← e.conjStarAlgEquiv_commutator,
        commute_map_iff (EquivLike.injective _)]

end Map

end SpectralTriple.RealStructure

/-! ### The alternative real structure -/

namespace EvenSpectralTriple.RealStructure

variable {S : EvenSpectralTriple A H} {n : ZMod 8} (R : S.RealStructure n)

/-- **The alternative real structure has the same opposite action.** Since the grading commutes
with `π`, `(Jγ) π(b⋆) (Jγ)⁻¹ = J π(b⋆) J⁻¹`: the opposite action of `Jγ` is that of `J`, with
sign `+1`. -/
@[simp]
theorem alternative_oppositeRep :
    R.alternative.oppositeRep S.rep = R.antiunitary.oppositeRep S.rep := by
  ext b x
  have h (y : H) : S.grading (star (S.rep b.unop) y) = star (S.rep b.unop) (S.grading y) := by
    simpa [ContinuousLinearMap.mul_def] using
      congrArg (fun T : H →L[ℂ] H ↦ T y) (S.commute_grading_rep b.unop).star_star.eq
  simp [h, R.grading_antiunitary, map_zsmul_unit, smul_smul, mul_assoc]

end EvenSpectralTriple.RealStructure

end TauCeti
