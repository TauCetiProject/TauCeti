/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SupportFunction

/-!
# Support functions of epigraphs and closed perspectives

Let `E` and `F` be real vector spaces paired by a bilinear form `B`. Points of `E × ℝ` and `F × ℝ`
are paired by `((x, r), (y, t)) ↦ B x y - t * r` (`TauCeti.epigraphPairing`). For this pairing, the
support function of the epigraph of `g : E → EReal` is, at a point `(y, t)`,

* `t * g⋆ (t⁻¹ • y)` for `t > 0`, where `g⋆` is the Legendre–Fenchel conjugate;
* the support function of the effective domain `{x | g x ≠ ⊤}` at `y` for `t = 0`;
* `⊤` for `t < 0`, provided that `g` is not identically `⊤`.

Now let `f` be a closed proper convex function on a locally convex space `E`, and let `B` represent
the continuous linear functionals on `E`. The *perspective* of `f` is the function
`(x, t) ↦ t * f (t⁻¹ • x)` on `t > 0`. The support function of the epigraph of `f⋆` extends it to
`E × ℝ`. This extension is closed proper convex, and it is the greatest lower semicontinuous
function on `E × ℝ` that lies below the perspective on `t > 0`. It is the *closed perspective* of
`f`. Its value at `(x, 0)` is the support function of the effective domain of `f⋆` at `x`.

## Main declarations

* `TauCeti.epigraphPairing B`: the pairing `((x, r), (y, t)) ↦ B x y - t * r`.
* `TauCeti.exists_epigraphPairing_eq`: if `B` represents every continuous linear functional on `E`,
  then `epigraphPairing B` represents every continuous linear functional on `E × ℝ`.
* `TauCeti.supportFunction_epigraph_of_pos`, `TauCeti.supportFunction_epigraph_zero` and
  `TauCeti.supportFunction_epigraph_of_neg`: the support function of an epigraph.
* `TauCeti.supportFunction_epigraph_fenchelConjugate_eq_ite`: the values of the closed perspective.
* `TauCeti.closedProperConvex_supportFunction_epigraph_fenchelConjugate`: the closed perspective is
  closed proper convex.
* `TauCeti.isGreatest_supportFunction_epigraph_fenchelConjugate`: the closed perspective is the
  greatest lower semicontinuous function below the perspective.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer 2017, Proposition 9.42, p. 172.
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §13.
-/

public section

noncomputable section

open Set

namespace TauCeti

section Pairing

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The pairing `((x, r), (y, t)) ↦ B x y - t * r` of `E × ℝ` with `F × ℝ`. With this sign, the
support function of the epigraph of `g` restricts to the conjugate of `g` at `t = 1`. -/
def epigraphPairing (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) : E × ℝ →ₗ[ℝ] F × ℝ →ₗ[ℝ] ℝ :=
  B.compl₁₂ (.fst ℝ E ℝ) (.fst ℝ F ℝ) -
    (LinearMap.mul ℝ ℝ).compl₁₂ (.snd ℝ E ℝ) (.snd ℝ F ℝ)

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {g : E → EReal} {t : ℝ}

/-- The defining formula for `epigraphPairing`. -/
@[simp]
theorem epigraphPairing_apply (p : E × ℝ) (q : F × ℝ) :
    epigraphPairing B p q = B p.1 q.1 - q.2 * p.2 := by
  simp [epigraphPairing, mul_comm]

/-- Exchanging the two arguments of `epigraphPairing B` exchanges those of `B`. -/
@[simp]
theorem flip_epigraphPairing : (epigraphPairing B).flip = epigraphPairing B.flip :=
  LinearMap.ext₂ fun q p ↦ by simp [mul_comm]

/-- The functionals `epigraphPairing B p` are continuous when the functionals `B x` are. -/
theorem continuous_epigraphPairing [TopologicalSpace F] (hB : ∀ x, Continuous (B x))
    (p : E × ℝ) : Continuous (epigraphPairing B p) := by
  simp only [funext (epigraphPairing_apply B p)]
  exact ((hB p.1).comp continuous_fst).sub (continuous_snd.mul continuous_const)

/-- The functionals `epigraphPairing B · q` are continuous when the functionals `B · y` are. -/
theorem continuous_epigraphPairing_apply_left [TopologicalSpace E]
    (hB : ∀ y, Continuous fun x ↦ B x y) (q : F × ℝ) :
    Continuous fun p ↦ epigraphPairing B p q := by
  have h := continuous_epigraphPairing B.flip hB q
  rwa [← flip_epigraphPairing] at h

variable {B} in
/-- If `B` represents every continuous linear functional on `E`, then `epigraphPairing B` represents
every continuous linear functional on `E × ℝ`. -/
theorem exists_epigraphPairing_eq [TopologicalSpace E]
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x) (ℓ : E × ℝ →L[ℝ] ℝ) :
    ∃ q, ∀ p, epigraphPairing B p q = ℓ p := by
  obtain ⟨y, hy⟩ := hB (ℓ.comp (.inl ℝ E ℝ))
  refine ⟨(y, -ℓ (0, 1)), fun p ↦ ?_⟩
  have hp : p = (p.1, 0) + p.2 • ((0 : E), (1 : ℝ)) := by simp
  conv_rhs => rw [hp, map_add, map_smul]
  simp [hy, mul_comm]

/-- At `t = 1`, the support function of the epigraph of `g` is the conjugate of `g`. -/
@[simp]
theorem supportFunction_epigraph_one (g : E → EReal) (y : F) :
    supportFunction (epigraphPairing B) {p : E × ℝ | g p.1 ≤ p.2} (y, 1) =
      fenchelConjugate B g y := by
  refine le_antisymm ((supportFunction_le_iff _).2 fun p hp ↦ ?_)
    (fenchelConjugate_le B fun x ↦ ?_)
  · rw [epigraphPairing_apply, one_mul, EReal.coe_sub]
    exact (EReal.sub_le_sub le_rfl hp).trans (sub_le_fenchelConjugate B g p.1 y)
  · have key {r : ℝ} (hr : g x ≤ r) : ((B x y - r : ℝ) : EReal) ≤
        supportFunction (epigraphPairing B) {p : E × ℝ | g p.1 ≤ p.2} (y, 1) := by
      simpa using le_supportFunction (epigraphPairing B) (C := {p : E × ℝ | g p.1 ≤ p.2})
        (x := (x, r)) hr (y, 1)
    induction hx : g x with
    | top => simp
    | coe r => exact_mod_cast key hx.le
    | bot =>
      -- Every real `r` satisfies `g x ≤ r`, so `key` gives arbitrarily large lower bounds.
      refine le_top.trans_eq ((EReal.eq_top_iff_forall_lt _).2 fun a ↦ ?_).symm
      refine lt_of_lt_of_le ?_ (key (r := B x y - (a + 1)) (by simp [hx]))
      exact_mod_cast (by linarith : a < B x y - (B x y - (a + 1)))

/-- For `t > 0`, the support function of the epigraph of `g` at `(y, t)` is the perspective
`t * g⋆ (t⁻¹ • y)` of the conjugate of `g`. -/
theorem supportFunction_epigraph_of_pos (g : E → EReal) (y : F) (ht : 0 < t) :
    supportFunction (epigraphPairing B) {p : E × ℝ | g p.1 ≤ p.2} (y, t) =
      t * fenchelConjugate B g (t⁻¹ • y) := by
  have hy : (y, t) = t • (t⁻¹ • y, (1 : ℝ)) := by
    rw [Prod.smul_mk, smul_inv_smul₀ ht.ne', smul_eq_mul, mul_one]
  rw [hy, supportFunction_smul _ _ ht, supportFunction_epigraph_one]

/-- At `t = 0`, the support function of the epigraph of `g` is the support function of the
effective domain of `g`. -/
@[simp]
theorem supportFunction_epigraph_zero (g : E → EReal) (y : F) :
    supportFunction (epigraphPairing B) {p : E × ℝ | g p.1 ≤ p.2} (y, 0) =
      supportFunction B {x | g x ≠ ⊤} y := by
  refine le_antisymm ((supportFunction_le_iff _).2 fun p hp ↦ ?_)
    ((supportFunction_le_iff _).2 fun x hx ↦ ?_)
  · simpa using le_supportFunction B (C := {x | g x ≠ ⊤})
      (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp) y
  · simpa using le_supportFunction (epigraphPairing B) (C := {p : E × ℝ | g p.1 ≤ p.2})
      (x := (x, (g x).toReal)) (EReal.le_coe_toReal hx) (y, 0)

/-- For `t < 0`, the support function of the epigraph of `g` is `⊤` at `(y, t)`, unless `g` is
identically `⊤`. -/
theorem supportFunction_epigraph_of_neg (hg : ∃ x, g x ≠ ⊤) (y : F) (ht : t < 0) :
    supportFunction (epigraphPairing B) {p : E × ℝ | g p.1 ≤ p.2} (y, t) = ⊤ := by
  obtain ⟨x, hx⟩ := hg
  refine EReal.eq_top_iff_forall_lt _ |>.2 fun a ↦ ?_
  -- The point `(x, r)` lies in the epigraph for all large `r`, and `B x y - t * r → ∞`.
  set r := max (g x).toReal ((B x y - (a + 1)) / t)
  have hmem : (x, r) ∈ {p : E × ℝ | g p.1 ≤ p.2} :=
    (EReal.le_coe_toReal hx).trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))
  have htr : t * r ≤ B x y - (a + 1) := by
    rw [mul_comm]
    exact (div_le_iff_of_neg ht).1 (le_max_right _ _)
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_)
    (le_supportFunction (epigraphPairing B) hmem (y, t))
  rw [epigraphPairing_apply]
  linarith

/-- If neither `g` nor its conjugate is identically `⊤`, then a lower semicontinuous function lying
below `t * g⋆ (t⁻¹ • y)` for `t > 0` lies below the support function of the epigraph of `g`
everywhere. -/
theorem le_supportFunction_epigraph [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    (hg : ∃ x, g x ≠ ⊤) (hg' : ∃ y, fenchelConjugate B g y ≠ ⊤) {G : F × ℝ → EReal}
    (hG : LowerSemicontinuous G)
    (hle : ∀ y, ∀ t : ℝ, 0 < t → G (y, t) ≤ t * fenchelConjugate B g (t⁻¹ • y)) :
    G ≤ supportFunction (epigraphPairing B) {p : E × ℝ | g p.1 ≤ p.2} := by
  rintro ⟨y, t⟩
  rcases lt_or_ge t 0 with ht | ht
  · rw [supportFunction_epigraph_of_neg B hg y ht]
    exact le_top
  · obtain ⟨z, hz⟩ := hg'
    refine le_supportFunction_of_lowerSemicontinuousAt (epigraphPairing B) (hG (y, t))
      (z := (z, 1)) (by rwa [supportFunction_epigraph_one]) (Filter.Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hts : 0 < t + s := add_pos_of_nonneg_of_pos ht hs
    have hyz : (y, t) + s • (z, (1 : ℝ)) = (y + s • z, t + s) := by simp
    rw [hyz, supportFunction_epigraph_of_pos B g _ hts]
    exact hle _ _ hts

end Pairing

section FenchelMoreau

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal}

/-- Let `f` be a convex lower semicontinuous function that is never `⊥`, and let `B` represent every
continuous linear functional. The support function of the epigraph of `f⋆` is `t * f (t⁻¹ • x)` at
`(x, t)` for `t > 0`, the support function of the effective domain of `f⋆` at `x` for `t = 0`, and
`⊤` for `t < 0`. -/
theorem supportFunction_epigraph_fenchelConjugate_eq_ite
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) (x : E) (t : ℝ) :
    supportFunction (epigraphPairing B.flip) {q : F × ℝ | fenchelConjugate B f q.1 ≤ q.2} (x, t) =
      if 0 < t then (t : EReal) * f (t⁻¹ • x)
      else if t = 0 then supportFunction B.flip {y | fenchelConjugate B f y ≠ ⊤} x else ⊤ := by
  split_ifs with hpos hzero
  · rw [supportFunction_epigraph_of_pos _ _ _ hpos,
      fenchelConjugate_flip_fenchelConjugate_eq hB hf hlsc hbot]
  · rw [hzero, supportFunction_epigraph_zero]
  · exact supportFunction_epigraph_of_neg _ (exists_fenchelConjugate_ne_top hB hf hlsc hbot) x
      (lt_of_le_of_ne (not_lt.1 hpos) hzero)

/-- Let `f` be a convex lower semicontinuous function that is never `⊥`, and let `B` represent the
continuous linear functionals. The support function of the epigraph of `f⋆`, which extends
`(x, t) ↦ t * f (t⁻¹ • x)` from `t > 0` to `E × ℝ`, is closed proper convex. -/
theorem closedProperConvex_supportFunction_epigraph_fenchelConjugate
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x) (hBc : ∀ y, Continuous fun x ↦ B x y)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) :
    ClosedProperConvex
      (supportFunction (epigraphPairing B.flip) {q : F × ℝ | fenchelConjugate B f q.1 ≤ q.2}) := by
  obtain ⟨y, hy⟩ := exists_fenchelConjugate_ne_top hB hf hlsc hbot
  exact closedProperConvex_supportFunction _ (continuous_epigraphPairing B.flip hBc)
    ⟨(y, (fenchelConjugate B f y).toReal), EReal.le_coe_toReal hy⟩

/-- **The closed perspective.** For a closed proper convex function `f` and a pairing `B` that
represents the continuous linear functionals, the support function of the epigraph of `f⋆` is the
greatest lower semicontinuous function on `E × ℝ` lying below `t * f (t⁻¹ • x)` for `t > 0`. -/
theorem isGreatest_supportFunction_epigraph_fenchelConjugate
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x) (hBc : ∀ y, Continuous fun x ↦ B x y)
    (hf : ClosedProperConvex f) :
    IsGreatest {G : E × ℝ → EReal | LowerSemicontinuous G ∧
        ∀ x, ∀ t : ℝ, 0 < t → G (x, t) ≤ t * f (t⁻¹ • x)}
      (supportFunction (epigraphPairing B.flip) {q : F × ℝ | fenchelConjugate B f q.1 ≤ q.2}) := by
  obtain ⟨hconv, hlsc, hbot, hdom⟩ := hf
  have hff : fenchelConjugate B.flip (fenchelConjugate B f) = f :=
    fenchelConjugate_flip_fenchelConjugate_eq hB hconv hlsc hbot
  refine ⟨⟨lowerSemicontinuous_supportFunction _ (continuous_epigraphPairing B.flip hBc) _,
    fun x t ht ↦ ?_⟩, fun G ⟨hG, hle⟩ ↦ ?_⟩
  · rw [supportFunction_epigraph_of_pos _ _ _ ht, hff]
  · exact le_supportFunction_epigraph B.flip (exists_fenchelConjugate_ne_top hB hconv hlsc hbot)
      (by rwa [hff]) hG (by rwa [hff])

end FenchelMoreau

end TauCeti
