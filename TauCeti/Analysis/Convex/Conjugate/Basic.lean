/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Convex.ClosedProperConvex
public import TauCeti.Data.EReal.Operations
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Data.EReal.Quantale

/-!
# The Legendre–Fenchel conjugate on a real dual pair

Let `E` and `F` be real vector spaces paired by a bilinear form `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, written
`⟪x, y⟫ = B x y`. The *Legendre–Fenchel conjugate* of an extended-real function `f : E → EReal` is
the function

`f⋆ y = ⨆ x, (⟪x, y⟫ - f x)`

on `F`. It is the basic operation of convex analysis: it turns a function into the supremum of
the affine functions `y ↦ ⟪x, y⟫ - f x` indexed by the points of `E`, so whatever `f` is, it is
convex, and it is lower semicontinuous for any topology on `F` making every functional `B x`
continuous. When the pairing is separating and `E` carries a locally convex topology compatible
with it (for instance the weak topology `σ(E, F)`), the Fenchel–Moreau theorem describes the
biconjugate `f⋆⋆`. If `f` lies above some affine function `x ↦ ⟪x, y⟫ + c` (so in particular `f`
never takes the value `⊥`), then `f⋆⋆` is the largest lower-semicontinuous convex minorant of
`f`; in particular `f⋆⋆ = f` when `f` is proper, convex and lower semicontinuous. If `f` has no
such affine minorant, for instance when `f x = ⊥` at some point
(`TauCeti.fenchelConjugate_eq_top_of_eq_bot`), then `f⋆ ≡ ⊤` and `f⋆⋆ ≡ ⊥`, even though the
lower-semicontinuous convex minorants of `f` need not all be `⊥`. The equality `f⋆⋆ = f` needs a
separation theorem and is proved in `TauCeti.Analysis.Convex.FenchelMoreau`, for a pairing that
represents every continuous linear functional. For a bare bilinear pairing only the inequality
`f⋆⋆ ≤ f` holds (for the zero pairing, `f⋆⋆` is the constant `⨅ x, f x`). This file contains the
algebraic part of the theory, valid on a bare dual pair: the conjugate itself, the Fenchel–Young
inequality, the antitone Galois connection between the functions on `E` and on `F` that the
conjugate and its transpose `B.flip` form, the biconjugate inequality `f⋆⋆ ≤ f` and the bound of
`f⋆⋆` from below by every affine minorant of `f`, the triple-conjugate identity `f⋆⋆⋆ = f⋆`, the
normalisation rule for an additive constant, the convexity of every conjugate, and its lower
semicontinuity for any topology on `F` making every functional `B x` continuous.

The extended-real conjugate has codomain `EReal`. Its supremum can be `+∞` even for a finite `f`,
and it is `-∞` exactly when `f ≡ +∞`. The only subtraction that occurs is `⟪x, y⟫ - f x`, a real
number minus an extended real, which is always defined and never of the form `∞ - ∞`; the value
`f x = -∞` gives the term `+∞`, and `f x = +∞` gives the term `-∞`, which contributes nothing to
the supremum. Consequently every statement that adds `f x` to `f⋆ y` carries the hypotheses that
keep `⊥ + ⊤` from arising, and those hypotheses are recorded exactly rather than replaced by a
blanket properness assumption.

For a self-paired real seminormed inner product space, `B` is `innerₗ E`, whose transpose is itself.
The two Galois-connection maps therefore coincide, and every conjugate is lower semicontinuous for
the seminorm topology, since the inner product is continuous in each variable.

## Main definitions

* `TauCeti.fenchelConjugate B f` — the Legendre–Fenchel conjugate `y ↦ ⨆ x, (B x y - f x)`.

* `TauCeti.legendreTransformToReal H` — the real representative for the inner product pairing.
  It agrees with the extended-real conjugate at finite values and sends `⊤` to zero.

## Main statements

* `TauCeti.sub_le_fenchelConjugate` and `TauCeti.le_add_fenchelConjugate` — the **Fenchel–Young
  inequality** `⟪x, y⟫ ≤ f x + f⋆ y`, in the subtraction form that needs no hypothesis and in the
  additive form that needs neither summand to be `-∞`;
* `TauCeti.fenchelConjugate_le_iff_fenchelConjugate_flip_le` and
  `TauCeti.fenchelConjugate_galoisConnection` — `f⋆ ≤ g` and `g⋆ ≤ f` both say that the pair
  `(f, g)` satisfies the Fenchel–Young inequality; the conjugate for `B` and the conjugate for
  the transposed pairing `B.flip` form an antitone Galois connection;
* `TauCeti.fenchelConjugate_iInf` — the conjugate of an infimum is the supremum of the conjugates;
* `TauCeti.fenchelConjugate_flip_fenchelConjugate_le` — the biconjugate inequality `f⋆⋆ ≤ f`,
  `TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate` — every affine minorant
  `x ↦ ⟪x, y⟫ + c` of `f` lies below `f⋆⋆`, and
  `TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate` — `f⋆⋆⋆ = f⋆`;
* `TauCeti.fenchelConjugate_eq_bot_iff` — `f⋆ y = -∞` exactly when `f ≡ +∞`, and
  `TauCeti.fenchelConjugate_eq_top_of_eq_bot` — `f⋆ ≡ +∞` as soon as `f` takes the value `-∞`;
* `TauCeti.fenchelConjugate_add_const` — adding a real constant to `f` subtracts it from `f⋆`;
  `TauCeti.fenchelConjugate_add_linear` — adding `B · q` translates `f⋆` by `q`, and
  `TauCeti.fenchelConjugate_add_affine` — adding `B · q + c` also subtracts `c`;
* `TauCeti.fenchelConjugate_const_mul` — positive scaling of `f` scales `f⋆` and inversely
  rescales its argument; `TauCeti.fenchelConjugate_comp_sub_const` — translating the input by
  `-a` adds `B a y` to the conjugate at `y`;
* `TauCeti.convex_epigraph_fenchelConjugate` — the real epigraph of a conjugate is convex, and
  `TauCeti.lowerSemicontinuous_fenchelConjugate` — a conjugate is lower semicontinuous for any
  topology on `F` making every functional `B x` continuous, such as the weak topology of the
  pairing, and `TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ` — for the inner product
  pairing of a real seminormed inner product space, every conjugate is lower semicontinuous;
* `TauCeti.closedProperConvex_fenchelConjugate` — for such a topology, the conjugate of a
  function finite somewhere is closed proper convex once it is finite somewhere, and
  `TauCeti.closedProperConvex_fenchelConjugate_innerₗ` — the same for the inner product pairing;
* `TauCeti.continuous_innerₗ_apply` and `TauCeti.continuous_innerₗ_apply_left` — the inner
  product pairing is continuous in each argument.

* `TauCeti.legendreTransformToReal_le_iff` and `TauCeti.inner_le_add_legendreTransformToReal` —
  the upper-bound characterization and the Fenchel–Young inequality at finite conjugate values;
* `TauCeti.legendreTransformToReal_anti` — `H ≤ K` implies `K⋆ q ≤ H⋆ q` at a finite
  conjugate value of `H`;
* `TauCeti.legendreTransformToReal_const_mul` — `(cH)⋆ q = c * H⋆ (c⁻¹ • q)` for `0 ≤ c`;
* `TauCeti.legendreTransformToReal_add_const` and `TauCeti.legendreTransformToReal_comp_sub_const` —
  at a finite conjugate value of `H`, adding `c` to `H` subtracts `c` from the real transform,
  and translating the input by `-a` adds `⟪a, q⟫` to the real transform at `q`.

## Implementation notes

The conjugate is a supremum, so `f x = +∞` is harmless and `f x = -∞` is the degenerate value,
whereas for the infimal `c`-transform of optimal transport the roles of the two infinities are
exchanged. Up to the sign change `c (x, y) = -B x y` and the negation of both potentials the two
transforms agree, but the sup-based normal form is the one used throughout convex analysis and
by the differentiability theory of convex functions, so it is developed on its own terms here.
The bridge between the two is a statement about the quadratic transport cost `‖x - y‖ ^ 2 / 2`,
whose `c`-concave potentials are exactly `‖x‖ ^ 2 / 2 - u x` for `u` a conjugate
(`TauCeti.MeasureTheory.OptimalTransport.CTransform.Quadratic`).

Convexity of a conjugate is stated as convexity of the real epigraph
`{p : F × ℝ | f⋆ p.1 ≤ p.2}` rather than through `ConvexOn`, whose scalar action would have to
be defined on `EReal`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §12.
* I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*, Classics in Applied
  Mathematics 28, SIAM 1999, Chapter I, §4.
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58, 2003,
  §2.1, for the Legendre transform in the setting of optimal transport.
-/

public section

noncomputable section

namespace TauCeti

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The Legendre–Fenchel conjugate of `f : E → EReal` with respect to the pairing `B`, the function
`y ↦ ⨆ x, (B x y - f x)` on `F`. The subtraction is of an extended real from a real, so it is
always defined; the supremum is `⊥` exactly when `f ≡ ⊤`, and it is `⊤` as soon as `f` takes the
value `⊥`. -/
def fenchelConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (y : F) : EReal :=
  ⨆ x, ((B x y : EReal) - f x)

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {g : F → EReal} {x : E} {y : F} {a : EReal}

/-- The defining formula for the Legendre–Fenchel conjugate. -/
theorem fenchelConjugate_apply (f : E → EReal) (y : F) :
    fenchelConjugate B f y = ⨆ x, ((B x y : EReal) - f x) := (rfl)

/-! ### The Fenchel–Young inequality -/

/-- **The Fenchel–Young inequality**, in the form that holds with no hypothesis: every point of `E`
bounds the conjugate from below. -/
theorem sub_le_fenchelConjugate (f : E → EReal) (x : E) (y : F) :
    (B x y : EReal) - f x ≤ fenchelConjugate B f y :=
  le_iSup (fun x => (B x y : EReal) - f x) x

/-- An upper bound for the conjugate at a point is an upper bound for every term of the
supremum. -/
theorem fenchelConjugate_le_iff :
    fenchelConjugate B f y ≤ a ↔ ∀ x, (B x y : EReal) - f x ≤ a :=
  iSup_le_iff

/-- A bound valid for every term of the supremum bounds the conjugate. -/
theorem fenchelConjugate_le (h : ∀ x, (B x y : EReal) - f x ≤ a) : fenchelConjugate B f y ≤ a :=
  iSup_le h

/-- The conjugate is `⊤` everywhere as soon as `f` takes the value `⊥` somewhere. -/
theorem fenchelConjugate_eq_top_of_eq_bot (hx : f x = ⊥) (y : F) :
    fenchelConjugate B f y = ⊤ :=
  top_le_iff.1 <| by
    have h := sub_le_fenchelConjugate B f x y
    rwa [hx, EReal.coe_sub_bot] at h

/-- The conjugate takes the value `⊥` exactly when `f` is identically `⊤`. -/
@[simp]
theorem fenchelConjugate_eq_bot_iff : fenchelConjugate B f y = ⊥ ↔ ∀ x, f x = ⊤ := by
  simp only [fenchelConjugate_apply, iSup_eq_bot, sub_eq_add_neg, EReal.add_eq_bot_iff,
    EReal.coe_ne_bot, false_or, EReal.neg_eq_bot_iff]

/-- The conjugate is not `⊥` as soon as `f` is finite or `⊥` somewhere. -/
theorem fenchelConjugate_ne_bot (hx : f x ≠ ⊤) (y : F) : fenchelConjugate B f y ≠ ⊥ :=
  fun h => hx ((fenchelConjugate_eq_bot_iff B).1 h x)

/-- **The Fenchel–Young inequality** in additive form, `⟪x, y⟫ ≤ f x + f⋆ y`, valid whenever
neither summand is `⊥`; the second summand is `⊥` only when `f ≡ ⊤`. -/
theorem le_add_fenchelConjugate (hx : f x ≠ ⊥) (hy : fenchelConjugate B f y ≠ ⊥) :
    (B x y : EReal) ≤ f x + fenchelConjugate B f y := by
  rcases eq_or_ne (f x) ⊤ with hx' | hx'
  · rw [hx', EReal.top_add_of_ne_bot hy]
    exact le_top
  · rw [add_comm]
    exact (EReal.sub_le_iff_le_add (.inl hx) (.inl hx')).1 (sub_le_fenchelConjugate B f x y)

/-- **The Fenchel–Young inequality** between real representatives, `B x y ≤ (f x).toReal +
(f⋆ y).toReal`, at points where `f x` and `f⋆ y` are both finite. -/
theorem le_toReal_add_toReal_fenchelConjugate (hx : f x ≠ ⊤)
    (hy : fenchelConjugate B f y ≠ ⊤) : B x y ≤ (f x).toReal + (fenchelConjugate B f y).toReal := by
  have hbot : f x ≠ ⊥ := fun h => hy (fenchelConjugate_eq_top_of_eq_bot B h y)
  have h := le_add_fenchelConjugate B hbot (fenchelConjugate_ne_bot B hx y)
  rwa [← EReal.coe_toReal hx hbot, ← EReal.coe_toReal hy (fenchelConjugate_ne_bot B hx y),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h

/-- The conjugate of the constant `⊤` is the constant `⊥`. -/
@[simp]
theorem fenchelConjugate_top (y : F) : fenchelConjugate B (⊤ : E → EReal) y = ⊥ :=
  (fenchelConjugate_eq_bot_iff B).2 fun _ => rfl

/-- The conjugate of the constant `⊥` is the constant `⊤`. -/
@[simp]
theorem fenchelConjugate_bot (y : F) : fenchelConjugate B (⊥ : E → EReal) y = ⊤ :=
  fenchelConjugate_eq_top_of_eq_bot B (x := 0) rfl y

/-! ### The Galois connection and the biconjugate -/

/-- `f⋆ ≤ g` and `g⋆ ≤ f`, the latter for the transposed pairing, both express the Fenchel–Young
inequality for the pair `(f, g)`, so they are equivalent, with no finiteness hypothesis. -/
theorem fenchelConjugate_le_iff_fenchelConjugate_flip_le :
    fenchelConjugate B f ≤ g ↔ fenchelConjugate B.flip g ≤ f := by
  constructor
  · intro h x
    refine fenchelConjugate_le B.flip fun y => ?_
    rw [LinearMap.flip_apply]
    exact EReal.coe_sub_le_comm.1 ((sub_le_fenchelConjugate B f x y).trans (h y))
  · intro h y
    refine fenchelConjugate_le B fun x => ?_
    have hxy := (sub_le_fenchelConjugate B.flip g y x).trans (h x)
    rw [LinearMap.flip_apply] at hxy
    exact EReal.coe_sub_le_comm.1 hxy

/-- The conjugate for `B` and the conjugate for the transposed pairing `B.flip` form an antitone
Galois connection between the functions on `E` and the functions on `F`. Order reversal, the
biconjugate inequality and the triple-conjugate identity are its standard consequences. -/
theorem fenchelConjugate_galoisConnection :
    GaloisConnection (fun g : (F → EReal)ᵒᵈ => fenchelConjugate B.flip (OrderDual.ofDual g))
      (fun f : E → EReal => OrderDual.toDual (fenchelConjugate B f)) := fun _ _ =>
  (fenchelConjugate_le_iff_fenchelConjugate_flip_le B).symm

/-- The conjugate reverses the pointwise order. -/
theorem fenchelConjugate_antitone : Antitone (fenchelConjugate B) := fun _ _ h y =>
  (fenchelConjugate_galoisConnection B).monotone_u h y

/-- **The conjugate of an infimum** is the supremum of the conjugates. -/
theorem fenchelConjugate_iInf {ι : Sort*} (f : ι → E → EReal) (y : F) :
    fenchelConjugate B (fun x ↦ ⨅ i, f i x) y = ⨆ i, fenchelConjugate B (f i) y := by
  refine le_antisymm (fenchelConjugate_le B fun x ↦ ?_) (iSup_le fun i ↦
    fenchelConjugate_antitone B (fun x ↦ iInf_le (fun i ↦ f i x) i) y)
  rw [EReal.coe_sub_le_comm]
  exact le_iInf fun i ↦ EReal.coe_sub_le_comm.1
    ((sub_le_fenchelConjugate B (f i) x y).trans (le_iSup (fun i ↦ fenchelConjugate B (f i) y) i))

/-- **The biconjugate inequality**: `f⋆⋆ ≤ f`, where the second conjugate is taken for the
transposed pairing. -/
theorem fenchelConjugate_flip_fenchelConjugate_le (f : E → EReal) :
    fenchelConjugate B.flip (fenchelConjugate B f) ≤ f :=
  (fenchelConjugate_galoisConnection B).l_u_le f

/-- The triple conjugate is the conjugate: `f⋆⋆⋆ = f⋆`. -/
theorem fenchelConjugate_fenchelConjugate_flip_fenchelConjugate (f : E → EReal) :
    fenchelConjugate B (fenchelConjugate B.flip (fenchelConjugate B f)) =
      fenchelConjugate B f :=
  OrderDual.toDual.injective ((fenchelConjugate_galoisConnection B).u_l_u_eq_u f)

/-- Every affine minorant `x ↦ B x y + c` of `f` lies below the biconjugate `f⋆⋆`: the
minorant bounds `f⋆ y` by `-c`. -/
theorem coe_add_le_fenchelConjugate_flip_fenchelConjugate {c : ℝ}
    (h : ∀ x, ((B x y + c : ℝ) : EReal) ≤ f x) (x : E) :
    ((B x y + c : ℝ) : EReal) ≤ fenchelConjugate B.flip (fenchelConjugate B f) x := by
  have hy : fenchelConjugate B f y ≤ ((-c : ℝ) : EReal) := fenchelConjugate_le B fun x' => by
    rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add]
    exact h x'
  have hxy := sub_le_fenchelConjugate B.flip (fenchelConjugate B f) y x
  rw [LinearMap.flip_apply] at hxy
  refine le_trans ?_ hxy
  rw [← sub_neg_eq_add, EReal.coe_sub]
  exact EReal.sub_le_sub le_rfl hy

/-- Adding a real constant to a function subtracts it from the conjugate. -/
@[simp]
theorem fenchelConjugate_add_const (f : E → EReal) (r : ℝ) (y : F) :
    fenchelConjugate B (fun x => f x + (r : EReal)) y = fenchelConjugate B f y - (r : EReal) := by
  simp only [fenchelConjugate_apply]
  conv_rhs => rw [sub_eq_add_neg, AddQuantale.iSup_add_distrib]
  exact iSup_congr fun x => (EReal.coe_sub_add_coe (f x) (B x y) r).trans (sub_eq_add_neg _ _)

/-- Adding the linear function `x ↦ B x q` to `f` translates the conjugate by `q`. -/
@[simp]
theorem fenchelConjugate_add_linear {F : Type*} [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (q y : F) :
    fenchelConjugate B (fun x => f x + (B x q : EReal)) y = fenchelConjugate B f (y - q) := by
  simp only [fenchelConjugate_apply]
  refine iSup_congr fun x => ?_
  generalize f x = a
  induction a with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe a =>
    norm_cast
    rw [map_sub]
    ring

/-- Adding the affine function `x ↦ B x q + c` to `f` translates the conjugate by `q` and
subtracts `c` from it. -/
theorem fenchelConjugate_add_affine {F : Type*} [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (q : F) (c : ℝ) (y : F) :
    fenchelConjugate B (fun x => f x + ((B x q + c : ℝ) : EReal)) y =
      fenchelConjugate B f (y - q) - (c : EReal) := by
  rw [← fenchelConjugate_add_linear, ← fenchelConjugate_add_const]
  simp only [EReal.coe_add, add_assoc]

/-- Positive real scaling of `f` scales its conjugate by `c` and rescales the dual argument
by `c⁻¹`. -/
theorem fenchelConjugate_const_mul {c : ℝ} (hc : 0 < c) (f : E → EReal) (y : F) :
    fenchelConjugate B (fun x ↦ (c : EReal) * f x) y =
      (c : EReal) * fenchelConjugate B f (c⁻¹ • y) := by
  simp only [fenchelConjugate_apply, EReal.mul_iSup (EReal.coe_pos.mpr hc) (EReal.coe_ne_top c)]
  refine iSup_congr fun x ↦ ?_
  have hpair : c * B x (c⁻¹ • y) = B x y := by
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le) (EReal.coe_ne_top c),
    ← EReal.coe_mul, hpair]

/-- Translating the input of `f` by `-a` adds the pairing with `a` to its conjugate. -/
theorem fenchelConjugate_comp_sub_const {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : X →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : X → EReal) (a : X) (y : F) :
    fenchelConjugate B (fun x ↦ f (x - a)) y = fenchelConjugate B f y + (B a y : EReal) := by
  simp only [fenchelConjugate_apply, AddQuantale.iSup_add_distrib]
  symm
  refine (Equiv.addRight a).iSup_congr fun x ↦ ?_
  simp only [Equiv.coe_addRight, map_add, LinearMap.add_apply, EReal.coe_add,
    add_sub_cancel_right]
  simp only [sub_eq_add_neg]
  exact add_right_comm _ _ _

/-! ### Convexity and lower semicontinuity -/

/-- The real epigraph `{(y, r) | f⋆ y ≤ r}` of a conjugate is convex: it is the intersection over
`x` of the half-spaces `{(y, r) | B x y - r ≤ f x}`, each of which is the whole space when
`f x = ⊤` and empty when `f x = ⊥`. -/
theorem convex_epigraph_fenchelConjugate (f : E → EReal) :
    Convex ℝ {p : F × ℝ | fenchelConjugate B f p.1 ≤ (p.2 : EReal)} := by
  have hset : {p : F × ℝ | fenchelConjugate B f p.1 ≤ (p.2 : EReal)} =
      ⋂ x, {p : F × ℝ | ((B x p.1 - p.2 : ℝ) : EReal) ≤ f x} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, fenchelConjugate_le_iff, EReal.coe_sub,
      EReal.coe_sub_le_comm]
  rw [hset]
  refine convex_iInter fun x => ?_
  generalize f x = z
  induction z with
  | bot =>
    simp only [le_bot_iff, EReal.coe_ne_bot, Set.ofPred_false]
    exact convex_empty
  | coe s =>
    simp only [EReal.coe_le_coe_iff]
    exact convex_halfSpace_le ((B x).comp (LinearMap.fst ℝ F ℝ) - LinearMap.snd ℝ F ℝ).isLinear s
  | top =>
    simp only [le_top, Set.ofPred_true]
    exact convex_univ

/-- A conjugate is lower semicontinuous for every topology on `F` in which each functional `B x`
is continuous, since it is a supremum of continuous or constant extended-real functions. -/
theorem lowerSemicontinuous_fenchelConjugate [TopologicalSpace F] (hB : ∀ x, Continuous (B x))
    (f : E → EReal) : LowerSemicontinuous (fenchelConjugate B f) := by
  refine lowerSemicontinuous_iSup fun x => ?_
  simpa only [sub_eq_add_neg, Function.comp_def] using EReal.lowerSemicontinuous_add.comp
    ((continuous_coe_real_ereal.comp (hB x)).prodMk (continuous_const (y := -f x)))

/-- For a pairing `B` whose functionals `B x` are all continuous, the conjugate of a function that
is finite somewhere is closed proper convex as soon as it is finite somewhere itself: it is always
convex and lower semicontinuous, and it never takes the value `⊥` because `f` is not identically
`⊤`. -/
theorem closedProperConvex_fenchelConjugate [TopologicalSpace F] (hB : ∀ x, Continuous (B x))
    (hx : f x ≠ ⊤) (hy : fenchelConjugate B f y ≠ ⊤) :
    ClosedProperConvex (fenchelConjugate B f) where
  convex_epigraph := convex_epigraph_fenchelConjugate B f
  lowerSemicontinuous := lowerSemicontinuous_fenchelConjugate B hB f
  ne_bot := fenchelConjugate_ne_bot B hx
  exists_ne_top := ⟨y, hy⟩

/-! ### The inner product pairing -/

section InnerProduct

open scoped InnerProductSpace

variable {G : Type*} [SeminormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The inner product pairing is continuous in its right argument: each functional
`y ↦ ⟪x, y⟫` is continuous. -/
theorem continuous_innerₗ_apply (x : G) : Continuous (innerₗ G x) :=
  (continuous_const.inner continuous_id).congr fun y => (innerₗ_apply_apply x y).symm

/-- The inner product pairing is continuous in its left argument: each functional
`x ↦ ⟪x, y⟫` is continuous. -/
theorem continuous_innerₗ_apply_left (y : G) : Continuous fun x => innerₗ G x y :=
  (continuous_id.inner continuous_const).congr fun x => (innerₗ_apply_apply x y).symm

/-- The Legendre–Fenchel conjugate for the pairing of a real seminormed inner product space is
lower semicontinuous, the inner product being continuous in each variable. -/
theorem lowerSemicontinuous_fenchelConjugate_innerₗ (f : G → EReal) :
    LowerSemicontinuous (fenchelConjugate (innerₗ G) f) :=
  lowerSemicontinuous_fenchelConjugate (innerₗ G) continuous_innerₗ_apply f

/-- For the inner product pairing, the conjugate of a function that is finite somewhere is closed
proper convex as soon as it is finite somewhere itself. -/
theorem closedProperConvex_fenchelConjugate_innerₗ {f : G → EReal} {x y : G} (hx : f x ≠ ⊤)
    (hy : fenchelConjugate (innerₗ G) f y ≠ ⊤) :
    ClosedProperConvex (fenchelConjugate (innerₗ G) f) :=
  closedProperConvex_fenchelConjugate (innerₗ G) continuous_innerₗ_apply hx hy

variable {H : G → ℝ}

/-- The real representative of the Fenchel conjugate for the inner product pairing.
It takes the value zero where the extended-real conjugate is infinite. -/
def legendreTransformToReal (H : G → ℝ) (q : G) : ℝ :=
  (fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q).toReal

/-- The real Legendre transform is the real representative of the extended-real conjugate. -/
theorem legendreTransformToReal_apply (H : G → ℝ) (q : G) :
    legendreTransformToReal H q =
      (fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q).toReal := by
  rw [legendreTransformToReal]

/-- Coercing the real transform recovers the Fenchel conjugate wherever it is finite. -/
theorem coe_legendreTransformToReal {q : G}
    (hq : fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    (legendreTransformToReal H q : EReal) =
      fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q := by
  rw [legendreTransformToReal_apply, EReal.coe_toReal hq
    (fenchelConjugate_ne_bot (innerₗ G) (x := 0) (EReal.coe_ne_top (H 0)) q)]

/-- Fenchel–Young for the real Legendre transform at a point of finite conjugate value. -/
theorem inner_le_add_legendreTransformToReal {q : G}
    (hq : fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q ≠ ⊤) (p : G) :
    ⟪p, q⟫_ℝ ≤ H p + legendreTransformToReal H q := by
  simpa only [innerₗ_apply_apply, EReal.toReal_coe, legendreTransformToReal_apply] using
    le_toReal_add_toReal_fenchelConjugate (innerₗ G) (EReal.coe_ne_top (H p)) hq

/-- At a finite conjugate value, a bound on the real transform is equivalent to the same bound
on every value of the tilted objective. -/
theorem legendreTransformToReal_le_iff {q : G} {a : ℝ}
    (hq : fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    legendreTransformToReal H q ≤ a ↔ ∀ p, ⟪p, q⟫_ℝ - H p ≤ a := by
  rw [← EReal.coe_le_coe_iff, coe_legendreTransformToReal hq, fenchelConjugate_le_iff]
  simp only [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]

/-- Where the extended-real conjugate is finite, the real Legendre transform is bounded below by
the negative of the original function's value at zero. -/
theorem neg_apply_zero_le_legendreTransformToReal {q : G}
    (hq : fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    -H 0 ≤ legendreTransformToReal H q := by
  simpa using sub_le_iff_le_add'.2 (inner_le_add_legendreTransformToReal hq 0)

/-- At a finite conjugate value of `H`, increasing `H` pointwise decreases its real Legendre
transform at `q`. -/
theorem legendreTransformToReal_anti {K : G → ℝ} (hHK : H ≤ K) {q : G}
    (hq : fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    legendreTransformToReal K q ≤ legendreTransformToReal H q := by
  have hle : fenchelConjugate (innerₗ G) (fun p ↦ (K p : EReal)) q ≤
      fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q :=
    fenchelConjugate_antitone (innerₗ G) (fun p ↦ EReal.coe_le_coe_iff.mpr (hHK p)) q
  exact EReal.coe_le_coe_iff.mp
    (by rwa [coe_legendreTransformToReal (ne_top_of_le_ne_top hq hle),
      coe_legendreTransformToReal hq])

/-- Multiplying `H` by a nonnegative `c` scales its real Legendre transform by `c` and rescales
its argument by `c⁻¹`. No finiteness hypothesis is required: the real representative sends
infinite conjugate values to zero. -/
theorem legendreTransformToReal_const_mul {c : ℝ} (hc : 0 ≤ c) (q : G) :
    legendreTransformToReal (fun p ↦ c * H p) q =
      c * legendreTransformToReal H (c⁻¹ • q) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_mul, legendreTransformToReal_apply, EReal.coe_zero, fenchelConjugate_apply,
      sub_zero, ← LinearMap.flip_apply (innerₗ G)]
    by_cases h : (innerₗ G).flip q = 0
    · rw [h]
      simp only [LinearMap.zero_apply, EReal.coe_zero, iSup_const, EReal.toReal_zero]
    · have hsurj : Function.Surjective ((innerₗ G).flip q) := LinearMap.surjective h
      rw [hsurj.iSup_comp (fun r : ℝ ↦ (r : EReal))]
      have htop : (⨆ r : ℝ, (r : EReal)) = ⊤ := by
        refine (EReal.eq_top_iff_forall_lt _).2 fun r ↦ ?_
        obtain ⟨s, hrs⟩ := exists_gt r
        exact (EReal.coe_lt_coe_iff.mpr hrs).trans_le (le_iSup (fun t : ℝ ↦ (t : EReal)) s)
      rw [htop, EReal.toReal_top]
  simp only [legendreTransformToReal_apply, EReal.coe_mul, fenchelConjugate_const_mul (innerₗ G) hc,
    EReal.toReal_mul, EReal.toReal_coe]

/-- Adding `c` to `H` subtracts `c` from its real Legendre transform at points where the
original conjugate is finite. -/
theorem legendreTransformToReal_add_const (c : ℝ) {q : G}
    (hq : fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    legendreTransformToReal (fun p ↦ H p + c) q = legendreTransformToReal H q - c := by
  have hbot : fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q ≠ ⊥ :=
    fenchelConjugate_ne_bot (innerₗ G) (x := 0) (EReal.coe_ne_top (H 0)) q
  simp only [legendreTransformToReal_apply, EReal.coe_add, fenchelConjugate_add_const,
    EReal.toReal_sub hq hbot (EReal.coe_ne_top c) (EReal.coe_ne_bot c), EReal.toReal_coe]

/-- Translating the input of `H` by `-a` adds `⟪a, q⟫_ℝ` to its real Legendre transform at `q`,
provided the original conjugate is finite there. -/
theorem legendreTransformToReal_comp_sub_const (a : G) {q : G}
    (hq : fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    legendreTransformToReal (fun p ↦ H (p - a)) q =
      legendreTransformToReal H q + ⟪a, q⟫_ℝ := by
  have hbot : fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q ≠ ⊥ :=
    fenchelConjugate_ne_bot (innerₗ G) (x := 0) (EReal.coe_ne_top (H 0)) q
  simp only [legendreTransformToReal_apply,
    fenchelConjugate_comp_sub_const (innerₗ G) (fun p ↦ (H p : EReal)) a q, innerₗ_apply_apply,
    EReal.toReal_add hq hbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]

/-- A function bounded below by `θ / 2 ‖·‖ ^ 2` plus a continuous affine function, `θ > 0`, has an
everywhere finite conjugate. -/
theorem fenchelConjugate_coe_ne_top_of_quadratic_minorant {θ : ℝ} (hθ : 0 < θ)
    (l : G →L[ℝ] ℝ) (c : ℝ)
    (hl : ∀ p, l p + c ≤ H p - θ / 2 * ‖p‖ ^ 2) (q : G) :
    fenchelConjugate (innerₗ G) (fun p ↦ (H p : EReal)) q ≠ ⊤ := by
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (θ⁻¹ / 2 * (‖q‖ + ‖l‖) ^ 2 - c))
    (fenchelConjugate_le (innerₗ G) fun p ↦ ?_)
  rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hθ' : θ⁻¹ * θ = 1 := inv_mul_cancel₀ hθ.ne'
  have hsq : 0 ≤ θ⁻¹ / 2 * (‖q‖ + ‖l‖ - θ * ‖p‖) ^ 2 :=
    mul_nonneg (div_nonneg (inv_nonneg.2 hθ.le) zero_le_two) (sq_nonneg _)
  have hpq : ⟪p, q⟫_ℝ - H p ≤ ‖p‖ * (‖q‖ + ‖l‖) - θ / 2 * ‖p‖ ^ 2 - c := by
    linarith [hl p, real_inner_le_norm p q, neg_abs_le (l p), l.le_opNorm p,
      Real.norm_eq_abs (l p)]
  linear_combination hpq + hsq - (‖p‖ * (‖q‖ + ‖l‖) - θ / 2 * ‖p‖ ^ 2) * hθ'

end InnerProduct

end TauCeti

end

end
