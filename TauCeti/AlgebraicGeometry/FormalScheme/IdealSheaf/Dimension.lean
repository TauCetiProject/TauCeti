/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.FormalScheme.Morphisms.SurjectiveCharts
import TauCeti.Data.ENat.Lattice
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.Topology.Separation.Basic

/-!
# Dimension and codimension of closed formal subschemes

Let `𝒥` be an ideal sheaf on a formal scheme `X` and let `Y = V(𝒥)` be the closed formal subscheme
which it defines. We define the dimension of `Y` and its codimension in `X` in terms of `𝒥`, through
the local rings `𝒪_{X,x} ⧸ 𝒥_x` of `Y`:

* `𝒥.subschemeDim` is the supremum of the Krull dimensions of the rings `𝒪_{X,x} ⧸ 𝒥_x`;
* `𝒥.subschemeLocalCodim x` is the difference `dim 𝒪_{X,x} - dim (𝒪_{X,x} ⧸ 𝒥_x)`, written with the
  heights of the maximal ideals as an element of `ℕ∞`;
* `𝒥.subschemeCodim` is the infimum of the local codimensions at the points of `Y`, which are the
  points with `𝒥_x ≠ 𝒪_{X,x}`.

If `Y` is given by a closed immersion `i` with ideal sheaf `𝒥 = ker i`, these are the dimension of
the formal scheme `Y` (`subschemeDim_ker`) and the codimension `TauCeti.FormalScheme.codim i`
(`subschemeCodim_ker`). The advantage of the definitions by `𝒥` is that they do not require a formal
scheme `Y` to be constructed, and that the closed formal subschemes contained in a fixed one form a
set which is closed under unions and intersections.

The underlying topological space of `X` does not determine these numbers. For the ideal sheaf `𝒥` of
the closed point of `Spf ℤ_p⟦t⟧`, a formal scheme with only one point, the codimension is `2`.

## Main definitions

* `subschemeDim`, `subschemeLocalCodim`, `subschemeCodim`: the dimension, the local codimension and
  the codimension of `V(𝒥)`.

## Main results

* `subschemeDim_anti`, `subschemeCodim_mono`: the dimension grows and the codimension decreases with
  the closed formal subscheme. More generally it suffices to compare the radicals of the stalks.
* `subschemeDim_mul_sup`, `subschemeCodim_mul_sup`: the dimension of a union is the maximum of the
  dimensions, and its codimension is the minimum of the codimensions. The ideal sheaf `𝒥 * 𝒦 ⊔ ℒ`
  describes a union `V(𝒥) ∪ V(𝒦)` inside `V(ℒ)`.
* `subschemeDim_ker`, `subschemeCodim_ker`: comparison with closed immersions.
* `ringKrullDim_quotient_stalkIdeal_le_of_specializes`, `subschemeLocalCodim_le_of_specializes`: the
  behaviour of the dimensions of the local rings and of the local codimensions under specialisation.
* `subschemeCodim_add_subschemeDim`: on a noetherian Cohen–Macaulay formal scheme of pure dimension
  `d`, codimension and dimension of a nonempty closed formal subscheme add up to `d`. On every
  formal scheme the sum is at most the dimension (`subschemeCodim_add_subschemeDim_le`).
* `toNat_sub_le_subschemeCodim_iff`: the resulting translation between the conditions
  `codim ≥ d - i` and `dim ≤ i`, for all integers `i`.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry IsLocalRing
open SheafOfModules.Submodule

namespace TauCeti.FormalScheme.IdealSheafData

variable {X Z : FormalScheme.{u}} {𝒥 𝒦 ℒ : X.IdealSheafData}

/-- The dimension of the closed formal subscheme `V(𝒥)`: the supremum of the Krull dimensions of its
local rings `𝒪_{X,x} ⧸ 𝒥_x`. At the points `x` outside `V(𝒥)` this ring is zero, of dimension `⊥`.
-/
noncomputable def subschemeDim (𝒥 : X.IdealSheafData) : WithBot ℕ∞ :=
  ⨆ x : X, ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x)

/-- The codimension of the closed formal subscheme `V(𝒥)` in `X` at a point `x`: the difference of
the dimensions of the local rings `𝒪_{X,x}` and `𝒪_{X,x} ⧸ 𝒥_x`, which are the heights of the
maximal ideals. The value is only meaningful at the points of `V(𝒥)`. -/
noncomputable def subschemeLocalCodim (𝒥 : X.IdealSheafData) (x : X) : ℕ∞ :=
  (maximalIdeal (X.presheaf.stalk x)).height -
    ((maximalIdeal (X.presheaf.stalk x)).map
      (Ideal.Quotient.mk (𝒥.stalkIdeal (R := X.sheaf) x))).height

/-- The codimension of the closed formal subscheme `V(𝒥)` in `X`: the infimum of the local
codimensions at the points of `V(𝒥)`, which are the points where the stalk of `𝒥` is a proper ideal.
The codimension of the empty formal subscheme is `⊤`. -/
noncomputable def subschemeCodim (𝒥 : X.IdealSheafData) : ℕ∞ :=
  ⨅ (x : X) (_ : 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤), 𝒥.subschemeLocalCodim x

/-- The dimension of `V(𝒥)` as a supremum over the points of `X`. -/
theorem subschemeDim_def (𝒥 : X.IdealSheafData) : 𝒥.subschemeDim =
    ⨆ x : X, ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x) :=
  (rfl)

/-- The local codimension as a difference of heights. -/
theorem subschemeLocalCodim_def (𝒥 : X.IdealSheafData) (x : X) : 𝒥.subschemeLocalCodim x =
    (maximalIdeal (X.presheaf.stalk x)).height -
      ((maximalIdeal (X.presheaf.stalk x)).map
        (Ideal.Quotient.mk (𝒥.stalkIdeal (R := X.sheaf) x))).height :=
  (rfl)

/-- The codimension of `V(𝒥)` as an infimum over the points of `V(𝒥)`. -/
theorem subschemeCodim_def (𝒥 : X.IdealSheafData) : 𝒥.subschemeCodim =
    ⨅ (x : X) (_ : 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤), 𝒥.subschemeLocalCodim x :=
  (rfl)

/-- The dimension of `V(𝒥)` is at most `n` if and only if that of every local ring is. -/
theorem subschemeDim_le_iff {n : WithBot ℕ∞} : 𝒥.subschemeDim ≤ n ↔
    ∀ x : X, ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x) ≤ n :=
  iSup_le_iff

/-- The dimension of a local ring of `V(𝒥)` is at most the dimension of `V(𝒥)`. -/
theorem ringKrullDim_quotient_stalkIdeal_le_subschemeDim (𝒥 : X.IdealSheafData) (x : X) :
    ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x) ≤ 𝒥.subschemeDim :=
  subschemeDim_le_iff.mp le_rfl x

/-- The codimension of `V(𝒥)` is at least `n` if and only if the local codimension at every point of
`V(𝒥)` is. -/
theorem le_subschemeCodim_iff {n : ℕ∞} : n ≤ 𝒥.subschemeCodim ↔
    ∀ x : X, 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤ → n ≤ 𝒥.subschemeLocalCodim x :=
  le_iInf₂_iff

/-- The codimension of `V(𝒥)` is at most the local codimension at a point of `V(𝒥)`. -/
theorem subschemeCodim_le_subschemeLocalCodim {x : X} (hx : 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤) :
    𝒥.subschemeCodim ≤ 𝒥.subschemeLocalCodim x :=
  le_subschemeCodim_iff.mp le_rfl x hx

/-- At a point of `V(𝒥)`, the local codimension and the dimension of the local ring of `V(𝒥)` add up
to the dimension of the local ring of `X`. -/
theorem coe_subschemeLocalCodim_add_ringKrullDim {x : X}
    (hx : 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤) :
    (𝒥.subschemeLocalCodim x : WithBot ℕ∞) +
        ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x) =
      ringKrullDim (X.presheaf.stalk x) := by
  have hle := ringKrullDim_quotient_le (R := X.presheaf.stalk x) (𝒥.stalkIdeal (R := X.sheaf) x)
  rw [← height_map_quotientMk_maximalIdeal_eq_ringKrullDim (R := X.presheaf.stalk x) hx,
    ← maximalIdeal_height_eq_ringKrullDim (R := X.presheaf.stalk x)] at hle ⊢
  rw [subschemeLocalCodim_def]
  exact_mod_cast tsub_add_cancel_of_le (WithBot.coe_le_coe.mp hle)

/-- The points outside `V(𝒥)` are those where the local ring of `V(𝒥)` has dimension `⊥`. -/
theorem ringKrullDim_quotient_stalkIdeal_eq_bot_iff {x : X} :
    ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x) = ⊥ ↔
      𝒥.stalkIdeal (R := X.sheaf) x = ⊤ := by
  rw [ringKrullDim_eq_bot_iff_subsingleton, Ideal.Quotient.subsingleton_iff]

/-- A point of `V(𝒥)` lies on `V(𝒦)` if the local ring of `V(𝒥)` has at most the dimension of that
of `V(𝒦)`. -/
private theorem stalkIdeal_ne_top_of_ringKrullDim_le {x : X}
    (hx : 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤)
    (h : ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x) ≤
      ringKrullDim (X.presheaf.stalk x ⧸ 𝒦.stalkIdeal (R := X.sheaf) x)) :
    𝒦.stalkIdeal (R := X.sheaf) x ≠ ⊤ := fun h' ↦
  hx (ringKrullDim_quotient_stalkIdeal_eq_bot_iff.mp
    (le_bot_iff.mp (h.trans_eq (ringKrullDim_quotient_stalkIdeal_eq_bot_iff.mpr h'))))

/-- At a point of `V(𝒥)`, the local codimension of `V(𝒥)` is at least that of `V(𝒦)` if the local
ring of `V(𝒥)` has at most the dimension of that of `V(𝒦)`. -/
theorem subschemeLocalCodim_le_of_ringKrullDim_le {x : X}
    (hx : 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤)
    (h : ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x) ≤
      ringKrullDim (X.presheaf.stalk x ⧸ 𝒦.stalkIdeal (R := X.sheaf) x)) :
    𝒦.subschemeLocalCodim x ≤ 𝒥.subschemeLocalCodim x := by
  have hx' := stalkIdeal_ne_top_of_ringKrullDim_le hx h
  rw [subschemeLocalCodim_def, subschemeLocalCodim_def]
  rw [← height_map_quotientMk_maximalIdeal_eq_ringKrullDim (R := X.presheaf.stalk x) hx,
    ← height_map_quotientMk_maximalIdeal_eq_ringKrullDim (R := X.presheaf.stalk x) hx'] at h
  exact tsub_le_tsub_left (WithBot.coe_le_coe.mp h) _

/-! ### Dependence on the ideal sheaf -/

/-- The dimension of `V(𝒥)` is at most that of `V(𝒦)` if the stalks of `𝒦` lie in the radicals of
those of `𝒥`. -/
theorem subschemeDim_le_of_forall_le_radical
    (h : ∀ x : X, 𝒦.stalkIdeal (R := X.sheaf) x ≤ (𝒥.stalkIdeal (R := X.sheaf) x).radical) :
    𝒥.subschemeDim ≤ 𝒦.subschemeDim :=
  subschemeDim_le_iff.mpr fun x ↦ (ringKrullDim_quotient_le_of_le_radical (h x)).trans
    (𝒦.ringKrullDim_quotient_stalkIdeal_le_subschemeDim x)

/-- A closed formal subscheme of `V(𝒦)` has at most the dimension of `V(𝒦)`. -/
theorem subschemeDim_anti (h : 𝒦 ≤ 𝒥) : 𝒥.subschemeDim ≤ 𝒦.subschemeDim :=
  subschemeDim_le_of_forall_le_radical fun x ↦
    (stalkIdeal_mono (R := X.sheaf) h x).trans Ideal.le_radical

/-- The codimension of `V(𝒥)` is at least that of `V(𝒦)` if the stalks of `𝒦` lie in the radicals of
those of `𝒥`. -/
theorem subschemeCodim_le_of_forall_le_radical
    (h : ∀ x : X, 𝒦.stalkIdeal (R := X.sheaf) x ≤ (𝒥.stalkIdeal (R := X.sheaf) x).radical) :
    𝒦.subschemeCodim ≤ 𝒥.subschemeCodim :=
  le_subschemeCodim_iff.mpr fun x hx ↦
    have hle := ringKrullDim_quotient_le_of_le_radical (h x)
    (subschemeCodim_le_subschemeLocalCodim (stalkIdeal_ne_top_of_ringKrullDim_le hx hle)).trans
      (subschemeLocalCodim_le_of_ringKrullDim_le hx hle)

/-- A closed formal subscheme of `V(𝒦)` has at least the codimension of `V(𝒦)`. -/
theorem subschemeCodim_mono (h : 𝒦 ≤ 𝒥) :
    𝒦.subschemeCodim ≤ 𝒥.subschemeCodim :=
  subschemeCodim_le_of_forall_le_radical fun x ↦
    (stalkIdeal_mono (R := X.sheaf) h x).trans Ideal.le_radical

/-- At every point, the dimension of the local ring of the union of two closed formal subschemes is
the maximum of the dimensions of their local rings. -/
private theorem ringKrullDim_quotient_stalkIdeal_mul_sup (h : ℒ ≤ 𝒥) (h' : ℒ ≤ 𝒦) (x : X) :
    ringKrullDim (X.presheaf.stalk x ⧸ (𝒥 * 𝒦 ⊔ ℒ).stalkIdeal (R := X.sheaf) x) =
      max (ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x))
        (ringKrullDim (X.presheaf.stalk x ⧸ 𝒦.stalkIdeal (R := X.sheaf) x)) := by
  rw [← ringKrullDim_quotient_inf, stalkIdeal_sup, stalkIdeal_mul]
  refine le_antisymm (ringKrullDim_quotient_le_of_le_radical ?_)
    (ringKrullDim_quotient_le_of_le_radical ?_)
  · exact Ideal.le_radical.trans ((Ideal.radical_mul _ _).ge.trans'
      (Ideal.radical_inf _ _).le |>.trans (Ideal.radical_mono le_sup_left))
  · exact (sup_le Ideal.mul_le_inf (le_inf (stalkIdeal_mono (R := X.sheaf) h x)
      (stalkIdeal_mono (R := X.sheaf) h' x))).trans Ideal.le_radical

/-- **The dimension of a union**, for closed formal subschemes `V(𝒥)` and `V(𝒦)` of `V(ℒ)`: it is
the maximum of the two dimensions. -/
theorem subschemeDim_mul_sup (h : ℒ ≤ 𝒥) (h' : ℒ ≤ 𝒦) :
    (𝒥 * 𝒦 ⊔ ℒ).subschemeDim = max 𝒥.subschemeDim 𝒦.subschemeDim := by
  simp only [subschemeDim_def, ringKrullDim_quotient_stalkIdeal_mul_sup h h']
  exact iSup_sup_eq

/-- **The codimension of a union**, for closed formal subschemes `V(𝒥)` and `V(𝒦)` of `V(ℒ)`: it is
the minimum of the two codimensions. -/
theorem subschemeCodim_mul_sup (h : ℒ ≤ 𝒥) (h' : ℒ ≤ 𝒦) :
    (𝒥 * 𝒦 ⊔ ℒ).subschemeCodim = min 𝒥.subschemeCodim 𝒦.subschemeCodim := by
  refine le_antisymm (le_min (subschemeCodim_mono (sup_le (mul_le_left (R := X.sheaf) _ _) h))
    (subschemeCodim_mono (sup_le (mul_le_right (R := X.sheaf) _ _) h')))
      (le_subschemeCodim_iff.mpr fun x hx ↦ ?_)
  -- at each point of the union, the local ring has the dimension of that of `V(𝒥)` or of `V(𝒦)`
  have hle {𝒜 : X.IdealSheafData}
      (h𝒜 : ringKrullDim (X.presheaf.stalk x ⧸ (𝒥 * 𝒦 ⊔ ℒ).stalkIdeal (R := X.sheaf) x) =
        ringKrullDim (X.presheaf.stalk x ⧸ 𝒜.stalkIdeal (R := X.sheaf) x)) :
      𝒜.subschemeCodim ≤ (𝒥 * 𝒦 ⊔ ℒ).subschemeLocalCodim x :=
    (subschemeCodim_le_subschemeLocalCodim (stalkIdeal_ne_top_of_ringKrullDim_le hx h𝒜.le)).trans
      (subschemeLocalCodim_le_of_ringKrullDim_le hx h𝒜.le)
  have hmax := ringKrullDim_quotient_stalkIdeal_mul_sup h h' x
  obtain hmax' | hmax' := max_choice
    (ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x))
    (ringKrullDim (X.presheaf.stalk x ⧸ 𝒦.stalkIdeal (R := X.sheaf) x))
  · exact min_le_of_left_le (hle (hmax.trans hmax'))
  · exact min_le_of_right_le (hle (hmax.trans hmax'))

/-- Only the empty closed formal subscheme has dimension `⊥`. -/
@[simp]
theorem subschemeDim_eq_bot_iff : 𝒥.subschemeDim = ⊥ ↔ 𝒥 = ⊤ := by
  simp only [subschemeDim_def, iSup_eq_bot, ringKrullDim_quotient_stalkIdeal_eq_bot_iff]
  exact (eq_top_iff_forall_stalkIdeal_eq_top (R := X.sheaf)).symm

/-- The empty closed formal subscheme has dimension `⊥`. -/
@[simp]
theorem subschemeDim_top : (⊤ : X.IdealSheafData).subschemeDim = ⊥ :=
  subschemeDim_eq_bot_iff.mpr rfl

/-- The dimension of `V(0) = X` is that of `X`. -/
@[simp]
theorem subschemeDim_bot : (⊥ : X.IdealSheafData).subschemeDim = X.dim := by
  rw [subschemeDim_def, dim_def]
  refine iSup_congr fun x ↦ ?_
  rw [stalkIdeal_bot]
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)

/-- The dimension of a closed formal subscheme is at most that of the ambient formal scheme. -/
theorem subschemeDim_le_dim (𝒥 : X.IdealSheafData) : 𝒥.subschemeDim ≤ X.dim :=
  (subschemeDim_anti bot_le).trans_eq subschemeDim_bot

/-- The empty closed formal subscheme has codimension `⊤`. -/
@[simp]
theorem subschemeCodim_top : (⊤ : X.IdealSheafData).subschemeCodim = ⊤ :=
  top_le_iff.mp (le_subschemeCodim_iff.mpr fun x hx ↦ (hx (stalkIdeal_top (R := X.sheaf) x)).elim)

/-- Every point of `X` lies on `V(0) = X`. -/
private theorem stalkIdeal_bot_ne_top (x : X) :
    (⊥ : X.IdealSheafData).stalkIdeal (R := X.sheaf) x ≠ ⊤ :=
  (stalkIdeal_bot (R := X.sheaf) x).trans_ne (bot_ne_top (α := Ideal (X.presheaf.stalk x)))

/-- The local codimension of `V(0) = X` in `X` is zero. -/
@[simp]
theorem subschemeLocalCodim_bot (x : X) : (⊥ : X.IdealSheafData).subschemeLocalCodim x = 0 := by
  have h := height_map_quotientMk_maximalIdeal_eq_ringKrullDim (R := X.presheaf.stalk x)
    (stalkIdeal_bot_ne_top x)
  have e : (X.presheaf.stalk x ⧸ (⊥ : X.IdealSheafData).stalkIdeal (R := X.sheaf) x) ≃+*
      X.presheaf.stalk x :=
    (Ideal.quotEquivOfEq (stalkIdeal_bot (R := X.sheaf) x)).trans (RingEquiv.quotientBot _)
  rw [ringKrullDim_eq_of_ringEquiv e,
    ← maximalIdeal_height_eq_ringKrullDim (R := X.presheaf.stalk x)] at h
  rw [subschemeLocalCodim_def, WithBot.coe_injective h, tsub_self]

/-- A nonempty formal scheme `X = V(0)` has codimension zero in itself. -/
@[simp]
theorem subschemeCodim_bot [Nonempty X] : (⊥ : X.IdealSheafData).subschemeCodim = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact nonpos_iff_eq_zero.mp ((subschemeCodim_le_subschemeLocalCodim
    (stalkIdeal_bot_ne_top x)).trans_eq (subschemeLocalCodim_bot x))

/-- The local codimension on a locally noetherian formal scheme is finite. -/
theorem subschemeLocalCodim_lt_top [X.IsLocallyNoetherian] (𝒥 : X.IdealSheafData) (x : X) :
    𝒥.subschemeLocalCodim x < ⊤ :=
  tsub_le_self.trans_lt (Ideal.height_lt_top_of_isPrime)

/-- On a locally noetherian formal scheme only the empty closed formal subscheme has codimension
`⊤`. -/
@[simp]
theorem subschemeCodim_eq_top_iff [X.IsLocallyNoetherian] : 𝒥.subschemeCodim = ⊤ ↔ 𝒥 = ⊤ := by
  simp only [subschemeCodim_def, iInf_eq_top, (𝒥.subschemeLocalCodim_lt_top _).ne, imp_false,
    not_not]
  exact (eq_top_iff_forall_stalkIdeal_eq_top (R := X.sheaf)).symm

/-- A closed formal subscheme whose codimension exceeds the dimension of `X` is empty. -/
theorem eq_top_of_dim_lt_subschemeCodim (h : X.dim < 𝒥.subschemeCodim) : 𝒥 = ⊤ := by
  refine (eq_top_iff_forall_stalkIdeal_eq_top (R := X.sheaf)).mpr fun x ↦ ?_
  by_contra hx
  refine h.not_ge ((WithBot.coe_le_coe.mpr ((subschemeCodim_le_subschemeLocalCodim hx).trans
    tsub_le_self)).trans ?_)
  exact (maximalIdeal_height_eq_ringKrullDim (R := X.presheaf.stalk x)).trans_le
    (ringKrullDim_stalk_le_dim x)

/-! ### Closed immersions

The comparison with a closed immersion `i : Z ⟶ X` does not require its ideal sheaf to be of finite
type: it suffices that `i` is a closed immersion of locally ringed spaces. -/

section ClosedImmersion

/-- The dimension of the quotient of the local ring of `X` by the stalk of the ideal sheaf of a
closed immersion `i : Z ⟶ X` is the dimension of the local ring of `Z`. -/
theorem ringKrullDim_quotient_stalkIdeal_ker (i : Z ⟶ X)
    [LocallyRingedSpace.IsClosedImmersion i.hom] (z : Z) :
    ringKrullDim (X.presheaf.stalk (i.hom.base z) ⧸
      (ker i).stalkIdeal (R := X.sheaf) (i.hom.base z)) = ringKrullDim (Z.presheaf.stalk z) := by
  rw [stalkIdeal_ker (LocallyRingedSpace.IsClosedImmersion.isClosedEmbedding i.hom).isInducing]
  exact ringKrullDim_eq_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective
      (LocallyRingedSpace.IsClosedImmersion.stalkMap_surjective i.hom z))

/-- **Comparison with closed immersions**: the dimension defined by the ideal sheaf of a closed
immersion `i : Z ⟶ X` is the dimension of `Z`. -/
@[simp]
theorem subschemeDim_ker (i : Z ⟶ X) [LocallyRingedSpace.IsClosedImmersion i.hom] :
    (ker i).subschemeDim = Z.dim := by
  refine le_antisymm (subschemeDim_le_iff.mpr fun x ↦ ?_) (dim_le_iff.mpr fun z ↦
    (ringKrullDim_quotient_stalkIdeal_ker i z).ge.trans
      ((ker i).ringKrullDim_quotient_stalkIdeal_le_subschemeDim _))
  by_cases hx : (ker i).stalkIdeal (R := X.sheaf) x = ⊤
  · exact (ringKrullDim_quotient_stalkIdeal_eq_bot_iff.mpr hx).trans_le bot_le
  · obtain ⟨z, rfl⟩ := (stalkIdeal_ker_ne_top_iff i).mp hx
    exact (ringKrullDim_quotient_stalkIdeal_ker i z).trans_le (ringKrullDim_stalk_le_dim z)

/-- The local codimension of `V(𝒥)` at a point `f z` of `V(𝒥)` is at least that of `f` at `z` if the
local ring of `V(𝒥)` at `f z` has at most the dimension of the local ring of `Z` at `z`. -/
private theorem localCodim_le_subschemeLocalCodim {f : Z ⟶ X} {z : Z}
    (hz : 𝒥.stalkIdeal (R := X.sheaf) (f.hom.base z) ≠ ⊤)
    (h : ringKrullDim (X.presheaf.stalk (f.hom.base z) ⧸
      𝒥.stalkIdeal (R := X.sheaf) (f.hom.base z)) ≤ ringKrullDim (Z.presheaf.stalk z)) :
    localCodim f z ≤ 𝒥.subschemeLocalCodim (f.hom.base z) := by
  rw [← height_map_quotientMk_maximalIdeal_eq_ringKrullDim
      (R := X.presheaf.stalk (f.hom.base z)) hz,
    ← maximalIdeal_height_eq_ringKrullDim] at h
  rw [localCodim_def, subschemeLocalCodim_def]
  exact tsub_le_tsub_left (WithBot.coe_le_coe.mp h) _

/-- The local codimension of `V(𝒥)` at a point `f z` of `V(𝒥)` is that of `f` at `z` if the local
ring of `V(𝒥)` at `f z` has the same dimension as the local ring of `Z` at `z`. -/
private theorem subschemeLocalCodim_eq_localCodim {f : Z ⟶ X} {z : Z}
    (hz : 𝒥.stalkIdeal (R := X.sheaf) (f.hom.base z) ≠ ⊤)
    (h : ringKrullDim (X.presheaf.stalk (f.hom.base z) ⧸
      𝒥.stalkIdeal (R := X.sheaf) (f.hom.base z)) = ringKrullDim (Z.presheaf.stalk z)) :
    𝒥.subschemeLocalCodim (f.hom.base z) = localCodim f z :=
  (subschemeLocalCodim_def _ _).trans (localCodim_eq_sub
    (maximalIdeal_height_eq_ringKrullDim (R := X.presheaf.stalk (f.hom.base z))).symm
    (h.symm.trans (height_map_quotientMk_maximalIdeal_eq_ringKrullDim
      (R := X.presheaf.stalk (f.hom.base z)) hz).symm)).symm

/-- The local codimension defined by the ideal sheaf of a closed immersion `i` is that of `i`. -/
@[simp]
theorem subschemeLocalCodim_ker (i : Z ⟶ X) [LocallyRingedSpace.IsClosedImmersion i.hom] (z : Z) :
    (ker i).subschemeLocalCodim (i.hom.base z) = localCodim i z :=
  subschemeLocalCodim_eq_localCodim ((stalkIdeal_ker_ne_top_iff i).mpr ⟨z, rfl⟩)
    (ringKrullDim_quotient_stalkIdeal_ker i z)

/-- **Comparison with closed immersions**: the codimension defined by the ideal sheaf of a closed
immersion `i` is that of `i`. -/
@[simp]
theorem subschemeCodim_ker (i : Z ⟶ X) [LocallyRingedSpace.IsClosedImmersion i.hom] :
    (ker i).subschemeCodim = codim i := by
  refine eq_of_forall_le_iff fun n ↦ le_subschemeCodim_iff.trans (Iff.trans ?_ le_codim_iff.symm)
  simp only [stalkIdeal_ker_ne_top_iff, Set.forall_mem_range, subschemeLocalCodim_ker]
  -- the points of `Z` are by definition those of its presheafed space
  exact Iff.rfl

end ClosedImmersion

/-! ### Charts -/

section Charts

variable [X.IsLocallyNoetherian]

/-- Let `S` be a set of sections of the structure sheaf over a neighbourhood `U` of a point `x` of a
locally noetherian formal scheme. Then `x` lies in the image of an open immersion `j : Spf A ⟶ U`
for a noetherian adic ring `A` with an ideal `𝔞` such that the ideals generated by the germs of `S`
in the local rings of `X` extend to the stalks of the ideal sheaf of `Spf (A ⧸ 𝔞) ⟶ Spf A`. -/
private theorem exists_stalkIdeal_ker_ofSpfMap_quotientMk_eq_map {U : Opens X} {x : X} (hx : x ∈ U)
    (S : Set (X.presheaf.obj (op U))) :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
      (_ : IsAdicRing A) (_ : IsNoetherianRing A) (j : ofSpf A ⟶ X) (𝔞 : Ideal A)
      (hj : ∀ q, j.hom.base q ∈ U),
      LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map j) ∧
      x ∈ Set.range j.hom.base ∧ ∀ q : ofSpf A,
        (ker (ofSpfMap (Ideal.Quotient.mk 𝔞)
          (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous)).stalkIdeal (R := (ofSpf A).sheaf) q =
        (Ideal.span (X.presheaf.germ U (j.hom.base q) (hj q) '' S)).map (j.hom.stalkMap q).hom := by
  obtain ⟨V, hV, hxV, hVU⟩ := X.exists_isAffineOpen_mem_le hx
  obtain ⟨A, _, _, _, _, f, hf, hfV⟩ := (isAffineOpen_def X V).mp hV
  have := isNoetherianRing_of_isOpenImmersion f
  have hjU (q : Spf.carrier A) : f.base q ∈ U := hVU (hfV.le ⟨q, rfl⟩)
  -- the sections in `S` pull back to elements of `A`, which generate `𝔞`
  choose a ha using Spf.exists_stalkMap_germ_eq_germ_topSectionsIso_inv f hjU
  have hgerm (q : Spf A) : (Spf A).presheaf.germ ⊤ q trivial ''
      ((Spf.topSectionsIso A).inv '' (a '' S)) =
        f.stalkMap q '' (X.presheaf.germ U (f.base q) (hjU q) '' S) := by
    simp only [Set.image_image, ha]
  refine ⟨A, _, _, _, _, this, ⟨f⟩, Ideal.span (a '' S), hjU, hf, hfV.ge hxV, fun q ↦ ?_⟩
  rw [Ideal.map_span]
  -- `hgerm` applies to `⟨f⟩ : ofSpf A ⟶ X`, since the locally ringed space underlying `ofSpf A` is
  -- by definition `Spf A` (`ofSpf_toLocallyRingedSpace`)
  exact (stalkIdeal_ker_ofSpfMap_quotientMk_eq_span rfl q).trans (congrArg Ideal.span (hgerm q))

/-- Near a point `x`, there is a formal scheme `Z ⟶ X` with surjective charts whose image contains
`V(𝒥)` and whose local rings have at least the dimensions of those of `V(𝒥)`, with equality at `x`.
If `𝒥` is of finite type, one can take `Z = V(𝒥)`. In general `Z` is defined by finitely many
sections of `𝒥` whose germs generate `𝒥_x`. -/
private theorem exists_hasSurjectiveCharts (𝒥 : X.IdealSheafData) (x : X) :
    ∃ (Z : FormalScheme.{u}) (f : Z ⟶ X) (U : Opens X), x ∈ U ∧ HasSurjectiveCharts f ∧
      Topology.IsInducing f.hom.base ∧
      (∀ y ∈ U, 𝒥.stalkIdeal (R := X.sheaf) y ≠ ⊤ → y ∈ Set.range f.hom.base) ∧
      (∀ z : Z, ringKrullDim (X.presheaf.stalk (f.hom.base z) ⧸
        𝒥.stalkIdeal (R := X.sheaf) (f.hom.base z)) ≤ ringKrullDim (Z.presheaf.stalk z)) ∧
      ∀ z : Z, f.hom.base z = x → ringKrullDim (Z.presheaf.stalk z) ≤
        ringKrullDim (X.presheaf.stalk (f.hom.base z) ⧸
          𝒥.stalkIdeal (R := X.sheaf) (f.hom.base z)) := by
  obtain ⟨U, hxU, S, -, hSN, hS⟩ := exists_finite_subset_sections_stalkIdeal_eq_span
    (R := X.sheaf) (N := 𝒥) (x := x)
    ((isNoetherianRing_iff_ideal_fg (X.presheaf.stalk x)).mp inferInstance _)
  have hle {y : X} (hy : y ∈ U) : Ideal.span (X.presheaf.germ U y hy '' S) ≤
      𝒥.stalkIdeal (R := X.sheaf) y := Ideal.span_le.mpr <| by
    rintro _ ⟨s, hs, rfl⟩
    exact germ_mem_stalkIdeal (R := X.sheaf) (hSN hs) hy
  obtain ⟨A, _, _, _, _, _, j, 𝔞, hjU, hj, hx, h⟩ :=
    exists_stalkIdeal_ker_ofSpfMap_quotientMk_eq_map hxU S
  set i := ofSpfMap (Ideal.Quotient.mk 𝔞) (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous
  -- the functor `forgetToLocallyRingedSpace` sends `j` to `j.hom` by definition
  have hjo : Topology.IsOpenEmbedding j.hom.base := hj.base_open
  have hbase (z : ofSpf (A ⧸ 𝔞)) : (i ≫ j).hom.base z = j.hom.base (i.hom.base z) := by
    rw [InducedCategory.comp_hom, LocallyRingedSpace.comp_base, TopCat.comp_app]
  -- the local rings of `Z = Spf (A ⧸ 𝔞)` are the quotients by the germs of `S`
  have hdim (z : ofSpf (A ⧸ 𝔞)) (hz : (i ≫ j).hom.base z ∈ U) :
      ringKrullDim (X.presheaf.stalk ((i ≫ j).hom.base z) ⧸
        Ideal.span (X.presheaf.germ U _ hz '' S)) =
          ringKrullDim ((ofSpf (A ⧸ 𝔞)).presheaf.stalk z) := by
    revert hz
    rw [hbase z]
    exact fun _ ↦ (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _
      (RingEquiv.ofBijective (j.hom.stalkMap (i.hom.base z)).hom
        (stalkMap_bijective_of_isOpenImmersion j _)) (h _))).trans
      (ringKrullDim_quotient_stalkIdeal_ker i z)
  have hU (z : ofSpf (A ⧸ 𝔞)) : (i ≫ j).hom.base z ∈ U := hbase z ▸ hjU (i.hom.base z)
  refine ⟨_, i ≫ j, U ⊓ ⟨_, hjo.isOpen_range⟩, ⟨hxU, hx⟩,
    (HasSurjectiveCharts.ofSpfMap_of_surjective _ Ideal.Quotient.mk_surjective)
      |>.comp_of_isOpenImmersion j, ?_, ?_, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · rw [InducedCategory.comp_hom, LocallyRingedSpace.comp_base, TopCat.coe_comp]
    exact hjo.isInducing.comp
      (LocallyRingedSpace.IsClosedImmersion.isClosedEmbedding i.hom).isInducing
  · rintro _ ⟨-, p, rfl⟩ hp
    obtain ⟨z, rfl⟩ := (stalkIdeal_ker_ne_top_iff i (y := p)).mp fun htop ↦ by
      -- the germs of `S` generate the unit ideal at `j p`, since they do so after the bijective map
      -- of local rings `𝒪_{X, j p} → 𝒪_{Spf A, p}`
      have hspan : Ideal.span (X.presheaf.germ U _ (hjU p) '' S) = ⊤ :=
        (Ideal.map_eq_top_of_bijective (j.hom.stalkMap p).hom
          (stalkMap_bijective_of_isOpenImmersion j p)).mp ((h p).symm.trans htop)
      exact hp (top_le_iff.mp (hspan.ge.trans (hle (hjU p))))
    exact ⟨z, hbase z⟩
  · exact (ringKrullDim_quotient_le_of_le_radical
      ((hle (hU z)).trans Ideal.le_radical)).trans_eq (hdim z _)
  · subst hz
    rw [hS]
    exact (hdim z hxU).ge

variable {x y : X}

/-- A specialisation `x ⤳ y` between points of `V(𝒥)` lifts to a formal scheme `Z ⟶ X` with
surjective charts, whose local ring at the lift of `x` has at least the dimension of that of `V(𝒥)`
at `x`, and whose local ring at the lift of `y` has the dimension of that of `V(𝒥)` at `y`. -/
private theorem exists_hasSurjectiveCharts_of_specializes (h : x ⤳ y)
    (hx : 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤) :
    ∃ (Z : FormalScheme.{u}) (f : Z ⟶ X) (z w : Z), HasSurjectiveCharts f ∧ z ⤳ w ∧
      f.hom.base z = x ∧ f.hom.base w = y ∧
      ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x) ≤
        ringKrullDim (Z.presheaf.stalk z) ∧
      ringKrullDim (X.presheaf.stalk y ⧸ 𝒥.stalkIdeal (R := X.sheaf) y) =
        ringKrullDim (Z.presheaf.stalk w) := by
  have hy := h.mem_closed (isClosed_setOf_stalkIdeal_ne_top (R := X.sheaf) (N := 𝒥)) hx
  obtain ⟨Z, f, U, hyU, hf, hind, hr, hd, hd'⟩ := 𝒥.exists_hasSurjectiveCharts y
  obtain ⟨z, rfl⟩ := hr x (h.mem_open U.isOpen hyU) hx
  obtain ⟨w, rfl⟩ := hr y hyU hy
  exact ⟨Z, f, z, w, hf, hind.specializes_iff.mp h, rfl, rfl, hd z, (hd w).antisymm (hd' w rfl)⟩

/-- On a locally noetherian formal scheme, the dimension of the local rings of `V(𝒥)` does not
decrease under specialisation. -/
theorem ringKrullDim_quotient_stalkIdeal_le_of_specializes (h : x ⤳ y) :
    ringKrullDim (X.presheaf.stalk x ⧸ 𝒥.stalkIdeal (R := X.sheaf) x) ≤
      ringKrullDim (X.presheaf.stalk y ⧸ 𝒥.stalkIdeal (R := X.sheaf) y) := by
  by_cases hx : 𝒥.stalkIdeal (R := X.sheaf) x = ⊤
  · exact (ringKrullDim_quotient_stalkIdeal_eq_bot_iff.mpr hx).trans_le bot_le
  obtain ⟨Z, f, z, w, hf, hzw, -, -, hd, hd'⟩ := exists_hasSurjectiveCharts_of_specializes h hx
  have := hf.isLocallyNoetherian
  exact (hd.trans (ringKrullDim_stalk_le_of_specializes hzw)).trans_eq hd'.symm

/-- On a locally noetherian formal scheme, the local codimension of `V(𝒥)` does not increase under
specialisation to a point where `X` is Cohen–Macaulay. -/
theorem subschemeLocalCodim_le_of_specializes (h : x ⤳ y)
    (hx : 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤) [Ring.IsCohenMacaulay (X.presheaf.stalk y)] :
    𝒥.subschemeLocalCodim y ≤ 𝒥.subschemeLocalCodim x := by
  have hy := h.mem_closed (isClosed_setOf_stalkIdeal_ne_top (R := X.sheaf) (N := 𝒥)) hx
  obtain ⟨Z, f, z, w, hf, hzw, rfl, rfl, hd, hd'⟩ := exists_hasSurjectiveCharts_of_specializes h hx
  rw [subschemeLocalCodim_eq_localCodim hy hd']
  exact (hf.localCodim_le_of_specializes hzw).trans (localCodim_le_subschemeLocalCodim hx hd)

end Charts

/-! ### The codimension formula -/

section Formula

variable {d : ℕ}

/-- The codimension and the dimension of a closed formal subscheme `V(𝒥)` of `X` add up to at most
the dimension of `X`. -/
theorem subschemeCodim_add_subschemeDim_le (𝒥 : X.IdealSheafData) :
    (𝒥.subschemeCodim : WithBot ℕ∞) + 𝒥.subschemeDim ≤ X.dim := by
  rw [subschemeDim_def, WithBot.add_iSup_enat]
  refine iSup_le fun x ↦ ?_
  by_cases hx : 𝒥.stalkIdeal (R := X.sheaf) x = ⊤
  · simp [ringKrullDim_quotient_stalkIdeal_eq_bot_iff.mpr hx]
  · exact ((add_le_add (WithBot.coe_le_coe.mpr (subschemeCodim_le_subschemeLocalCodim hx))
      le_rfl).trans_eq (coe_subschemeLocalCodim_add_ringKrullDim hx)).trans
        (ringKrullDim_stalk_le_dim x)

/-- A nonempty closed formal subscheme of a formal scheme of dimension at most `d` has finite
codimension `m` and finite dimension `n`, with `m + n ≤ d`. -/
theorem exists_subschemeCodim_eq_natCast_subschemeDim_eq_natCast (hd : X.dim ≤ d) (h𝒥 : 𝒥 ≠ ⊤) :
    ∃ m n : ℕ, 𝒥.subschemeCodim = m ∧ 𝒥.subschemeDim = n ∧ m + n ≤ d := by
  have h := 𝒥.subschemeCodim_add_subschemeDim_le.trans hd
  have hdim := mt subschemeDim_eq_bot_iff.mp h𝒥
  generalize 𝒥.subschemeCodim = c at h ⊢
  generalize 𝒥.subschemeDim = e at h hdim ⊢
  lift e to ℕ∞ using hdim
  norm_cast at h
  lift c to ℕ using (le_self_add.trans_lt (h.trans_lt (ENat.natCast_lt_top d))).ne
  lift e to ℕ using (le_add_self.trans_lt (h.trans_lt (ENat.natCast_lt_top d))).ne
  exact ⟨c, e, rfl, rfl, by exact_mod_cast h⟩

/-- On a formal scheme of dimension at most `d`, a closed formal subscheme `V(𝒥)` of codimension at
least `d - i` has dimension at most `i`. Here `i` is any integer. -/
theorem subschemeDim_lt_of_toNat_sub_le_subschemeCodim (hd : X.dim ≤ d) {i : ℤ}
    (hi : ((d - i).toNat : ℕ∞) ≤ 𝒥.subschemeCodim) :
    𝒥.subschemeDim < ((i + 1).toNat : ℕ) := by
  obtain rfl | h𝒥 := eq_or_ne 𝒥 ⊤
  · exact subschemeDim_top.trans_lt (WithBot.bot_lt_natCast _)
  obtain ⟨m, n, hm, hn, h⟩ := exists_subschemeCodim_eq_natCast_subschemeDim_eq_natCast hd h𝒥
  rw [hm] at hi
  rw [hn]
  norm_cast at hi ⊢
  omega

variable [X.IsNoetherian]

/-- **The codimension formula.** On a noetherian Cohen–Macaulay formal scheme of pure dimension `d`,
the codimension and the dimension of a nonempty closed formal subscheme `V(𝒥)` add up to `d`. -/
theorem subschemeCodim_add_subschemeDim [X.IsCohenMacaulay] (hd : X.HasPureDim d) (h𝒥 : 𝒥 ≠ ⊤) :
    (𝒥.subschemeCodim : WithBot ℕ∞) + 𝒥.subschemeDim = d := by
  refine (𝒥.subschemeCodim_add_subschemeDim_le.trans hd.dim_le).antisymm ?_
  -- the codimension is attained, and then also at a closed point
  obtain ⟨x₀, hx₀⟩ := not_forall.mp
    (mt (eq_top_iff_forall_stalkIdeal_eq_top (R := X.sheaf)).mpr h𝒥)
  have : Nonempty {x : X // 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤} := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨⟨x, hx⟩, hmin⟩ := ciInf_mem
    fun x : {x : X // 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤} ↦ 𝒥.subschemeLocalCodim x
  rw [iInf_subtype, ← subschemeCodim_def] at hmin
  obtain ⟨y, hxy, hcl⟩ := exists_specializes_isClosed_singleton x
  have hy := hxy.mem_closed (isClosed_setOf_stalkIdeal_ne_top (R := X.sheaf) (N := 𝒥)) hx
  rw [← hd.ringKrullDim_stalk_eq y hcl, ← coe_subschemeLocalCodim_add_ringKrullDim hy, ← hmin]
  exact add_le_add (WithBot.coe_le_coe.mpr (subschemeLocalCodim_le_of_specializes hxy hx))
    (𝒥.ringKrullDim_quotient_stalkIdeal_le_subschemeDim y)

/-- **Translation between dimension and codimension.** On a noetherian Cohen–Macaulay formal scheme
of pure dimension `d`, a closed formal subscheme `V(𝒥)` has codimension at least `d - i` if and only
if it has dimension at most `i`. Here `i` is any integer: for `i < 0` both conditions say that
`V(𝒥)` is empty, and for `i ≥ d` both are void. -/
theorem toNat_sub_le_subschemeCodim_iff [X.IsCohenMacaulay] (hd : X.HasPureDim d) (i : ℤ) :
    ((d - i).toNat : ℕ∞) ≤ 𝒥.subschemeCodim ↔ 𝒥.subschemeDim < ((i + 1).toNat : ℕ) := by
  refine ⟨subschemeDim_lt_of_toNat_sub_le_subschemeCodim hd.dim_le, fun hi ↦ ?_⟩
  obtain rfl | h𝒥 := eq_or_ne 𝒥 ⊤
  · simp
  have h := subschemeCodim_add_subschemeDim hd h𝒥
  obtain ⟨m, n, hm, hn, -⟩ :=
    exists_subschemeCodim_eq_natCast_subschemeDim_eq_natCast hd.dim_le h𝒥
  rw [hm, hn] at h
  rw [hn] at hi
  rw [hm]
  norm_cast at h hi ⊢
  omega

end Formula

end TauCeti.FormalScheme.IdealSheafData
