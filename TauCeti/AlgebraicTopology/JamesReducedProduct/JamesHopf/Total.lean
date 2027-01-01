/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Filtration
public import TauCeti.Topology.WedgeSum

/-!
# The total James–Hopf map

Let `(X, x₀)` be a pointed space, `J X` its James reduced product and `J_r X` the stages of the
word-length filtration. When `{x₀}` is closed and `Xʳ⁺¹` is compactly generated, the quotient
`J_(r+1) X / J_r X` is the `(r + 1)`-fold smash power of `X`
(`TauCeti.JamesReducedProduct.filtrationQuotientHomeomorph`). The **total James–Hopf map**

`H : J X → J(⋁ᵣ J_(r+1) X / J_r X)`

(`TauCeti.JamesReducedProduct.totalJamesHopf`) sends a reduced word to the word of all its nonempty
subwords, a subword of length `r + 1` being read in the summand `J_(r+1) X / J_r X`. It is
determined by `H 1 = 1` and the recursion

`H (x w) = [x] · (x ∧ H w) · H w`

(`TauCeti.JamesReducedProduct.totalJamesHopf_letter_mul`), where `x ∧ H w` is the image of `H w`
under the map that multiplies each subword by `x` on the left. The recursion lists the subword `x`,
then the subwords `x v` for the nonempty subwords `v` of `w`, then the nonempty subwords of `w`. The
map `H` is continuous and natural. The James–Hopf map `TauCeti.JamesReducedProduct.jamesHopf`
lists only the subwords of length two.

The main property is `TauCeti.JamesReducedProduct.map_proj_totalJamesHopf`: a word of length at most
`r + 1` has at most one subword of length `r + 1`, namely itself. So, on `J_(r+1) X`, the map `H`
followed by the projection to the summand `J_(r+1) X / J_r X` is the collapse
`J_(r+1) X → J_(r+1) X / J_r X`, followed by the inclusion of the one-letter words. This is the
input to the splitting of `J X` into the quotients `J_(r+1) X / J_r X` after suspension.

## Main definitions

* `TauCeti.JamesReducedProduct.FiltrationWedge`: the wedge sum `⋁ᵣ J_(r+1) X / J_r X`.
* `TauCeti.JamesReducedProduct.filtrationWedgeLetterMul`: multiplication by a letter on it, which
  carries the summand `J_(r+1) X / J_r X` to the next summand `J_(r+2) X / J_(r+1) X`.
* `TauCeti.JamesReducedProduct.totalJamesHopf`: the total James–Hopf map.

## Main results

* `TauCeti.JamesReducedProduct.totalJamesHopf_letter_mul`: the recursion.
* `TauCeti.JamesReducedProduct.length_totalJamesHopf`: a reduced word of length `n` goes to a
  reduced word of length `2 ^ n - 1`.
* `TauCeti.JamesReducedProduct.map_proj_totalJamesHopf`: the projections of `H` on the stages.
* `TauCeti.JamesReducedProduct.totalJamesHopf_map`: naturality, for the map
  `TauCeti.JamesReducedProduct.filtrationWedgeMap` induced on the wedge.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 4.I and 4.J.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.2.
-/

public section

noncomputable section

universe u v

open Set Topology

namespace TauCeti

namespace JamesReducedProduct

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-! ### The wedge of the filtration quotients -/

variable (X x₀) in
/-- The wedge sum `⋁ᵣ J_(r+1) X / J_r X` of the quotients of consecutive stages of the word-length
filtration. When `{x₀}` is closed and `Xʳ⁺¹` is compactly generated, the `r`-th summand is the
`(r + 1)`-fold smash power of `X` (`TauCeti.JamesReducedProduct.filtrationQuotientHomeomorph`). -/
abbrev FiltrationWedge : Type u :=
  WedgeSum fun r : ℕ => (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint

variable (X x₀) in
/-- The wedge point of `⋁ᵣ J_(r+1) X / J_r X`. -/
abbrev filtrationWedgeBase : FiltrationWedge X x₀ :=
  WedgeSum.base fun r : ℕ => (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint

variable (X x₀) in
/-- The inclusion of the summand `J_(r+1) X / J_r X` into the wedge sum. -/
abbrev filtrationWedgeIncl (r : ℕ) :
    C((filtrationPair X x₀ r).ordinaryPairQuotient, FiltrationWedge X x₀) :=
  WedgeSum.incl (fun r : ℕ => (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint) r

variable (X x₀) in
/-- The projection of the wedge sum onto the summand `J_(r+1) X / J_r X`. -/
abbrev filtrationWedgeProj (r : ℕ) :
    C(FiltrationWedge X x₀, (filtrationPair X x₀ r).ordinaryPairQuotient) :=
  WedgeSum.proj (fun r : ℕ => (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint) r

/-- Left multiplication by the letter `x` on the wedge of the filtration quotients. It maps the
summand `J_(r+1) X / J_r X` to the summand `J_(r+2) X / J_(r+1) X`, sending the class of a word `w`
to the class of `x w`. -/
def filtrationWedgeLetterMul (x : X) : C(FiltrationWedge X x₀, FiltrationWedge X x₀) :=
  WedgeSum.lift (fun r => (filtrationWedgeIncl X x₀ (r + 1)).comp (filtrationQuotientLetterMul x r))
    (filtrationWedgeBase X x₀) fun r => by simp

@[simp]
theorem filtrationWedgeLetterMul_incl (x : X) (r : ℕ)
    (z : (filtrationPair X x₀ r).ordinaryPairQuotient) :
    filtrationWedgeLetterMul x (filtrationWedgeIncl X x₀ r z) =
      filtrationWedgeIncl X x₀ (r + 1) (filtrationQuotientLetterMul x r z) := by
  rw [filtrationWedgeLetterMul, WedgeSum.lift_incl, ContinuousMap.comp_apply]

@[simp]
theorem filtrationWedgeLetterMul_base (x : X) :
    filtrationWedgeLetterMul x (filtrationWedgeBase X x₀) = filtrationWedgeBase X x₀ :=
  WedgeSum.lift_base _ _ _

/-- Multiplication by the letter of the basepoint is constant. -/
@[simp]
theorem filtrationWedgeLetterMul_basepoint_left (z : FiltrationWedge X x₀) :
    filtrationWedgeLetterMul x₀ z = filtrationWedgeBase X x₀ := by
  induction z using WedgeSum.ind with
  | base => simp
  | incl r z => simp

/-- Multiplication by a letter other than the basepoint collapses only the wedge point. -/
theorem filtrationWedgeLetterMul_eq_base_iff {x : X} (hx : x ≠ x₀) {z : FiltrationWedge X x₀} :
    filtrationWedgeLetterMul x z = filtrationWedgeBase X x₀ ↔ z = filtrationWedgeBase X x₀ := by
  induction z using WedgeSum.ind with
  | base => simp
  | incl r z => simp [filtrationQuotientLetterMul_eq_basepoint_iff hx]

/-- Left multiplication by a letter on the wedge carries the summand `J_(r+1) X / J_r X` to the
next summand `J_(r+2) X / J_(r+1) X`: followed by the projection to the latter, it is the projection
to the former followed by multiplication by the letter. -/
@[simp]
theorem filtrationWedgeProj_succ_letterMul (x : X) (r : ℕ) (z : FiltrationWedge X x₀) :
    filtrationWedgeProj X x₀ (r + 1) (filtrationWedgeLetterMul x z) =
      filtrationQuotientLetterMul x r (filtrationWedgeProj X x₀ r z) := by
  induction z using WedgeSum.ind with
  | base => simp
  | incl s z =>
    obtain rfl | h := eq_or_ne s r
    · simp
    · rw [filtrationWedgeLetterMul_incl, WedgeSum.proj_incl_of_ne (by simpa using h),
        WedgeSum.proj_incl_of_ne h, filtrationQuotientLetterMul_basepoint]

/-- Left multiplication by a letter on the wedge has trivial projection to the first summand
`J₁ X / J₀ X`. -/
@[simp]
theorem filtrationWedgeProj_zero_letterMul (x : X) (z : FiltrationWedge X x₀) :
    filtrationWedgeProj X x₀ 0 (filtrationWedgeLetterMul x z) =
      (filtrationPair X x₀ 0).ordinaryPairQuotientBasepoint := by
  induction z using WedgeSum.ind with
  | base => simp
  | incl s z => rw [filtrationWedgeLetterMul_incl, WedgeSum.proj_incl_of_ne s.succ_ne_zero]

/-- Multiplication by a letter on the wedge of the filtration quotients is jointly continuous when
the letter runs through a continuous family parametrized by a locally compact and compactly
generated space. -/
theorem continuous_filtrationWedgeLetterMul {K : Type v} [TopologicalSpace K]
    [LocallyCompactSpace K] [UCompactlyGeneratedSpace.{u} K]
    {g : K → X} (hg : Continuous g) :
    Continuous fun p : K × FiltrationWedge X x₀ => filtrationWedgeLetterMul (g p.1) p.2 := by
  let F (r : ℕ) : C(K × (filtrationPair X x₀ r).ordinaryPairQuotient, FiltrationWedge X x₀) :=
    (filtrationWedgeIncl X x₀ (r + 1)).comp
      ⟨_, continuous_filtrationQuotientLetterMul (x₀ := x₀) hg r⟩
  have hF (r : ℕ) (k : K) : F r (k, (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint) =
      ContinuousMap.const K (filtrationWedgeBase X x₀) k := by simp [F]
  refine (WedgeSum.liftProd F _ hF).continuous.congr fun ⟨k, z⟩ => ?_
  induction z using WedgeSum.ind with
  | base => exact (WedgeSum.liftProd_base F _ hF k).trans (by simp)
  | incl r z => exact (WedgeSum.liftProd_incl F _ hF k r z).trans (by simp [F])

/-! ### The total James–Hopf map -/

variable (x₀) in
/-- The one-letter subword `x`, as a point of the summand `J₁ X / J₀ X` of the wedge. -/
def filtrationWedgeLetter (x : X) : FiltrationWedge X x₀ :=
  filtrationWedgeIncl X x₀ 0
    ((filtrationPair X x₀ 0).ordinaryPairQuotientπ ⟨letter x, letter_mem_filtration_one x⟩)

theorem filtrationWedgeLetter_def (x : X) : filtrationWedgeLetter x₀ x =
    filtrationWedgeIncl X x₀ 0
      ((filtrationPair X x₀ 0).ordinaryPairQuotientπ ⟨letter x, letter_mem_filtration_one x⟩) :=
  (rfl)

@[simp]
theorem filtrationWedgeLetter_eq_base_iff {x : X} :
    filtrationWedgeLetter x₀ x = filtrationWedgeBase X x₀ ↔ x = x₀ := by
  rw [filtrationWedgeLetter_def, WedgeSum.incl_eq_base_iff,
    filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff]
  simp

@[fun_prop]
theorem continuous_filtrationWedgeLetter {Z : Type v} [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{u} Z] {g : Z → X} (hg : Continuous g) :
    Continuous fun z => filtrationWedgeLetter x₀ (g z) :=
  (filtrationWedgeIncl X x₀ 0).continuous.comp <|
    (filtrationPair X x₀ 0).ordinaryPairQuotientπ.hom.continuous.comp
      ((continuous_letter hg).subtype_mk _)

variable (x₀) in
/-- One step of the recursion defining the total James–Hopf map: from the word of the nonempty
subwords of `w` to that of `x w`. -/
private def totalJamesHopfStep (x : X) :
    Function.End (JamesReducedProduct (FiltrationWedge X x₀) (filtrationWedgeBase X x₀)) := fun u =>
  letter (filtrationWedgeLetter x₀ x) *
    map (filtrationWedgeLetterMul x) (filtrationWedgeLetterMul_base x) u * u

private theorem totalJamesHopfStep_basepoint :
    totalJamesHopfStep x₀ x₀ = 1 := by
  funext u
  rw [totalJamesHopfStep, filtrationWedgeLetter_eq_base_iff.2 rfl, letter_basepoint, one_mul,
    map_eq_one_of_forall_eq _ filtrationWedgeLetterMul_basepoint_left, one_mul,
    Function.End.one_def, id]

/-- The total James–Hopf map as a function. The steps are self-maps, the step of the basepoint is
the identity, so they define an action of the monoid `J X`; the map is the orbit of `1`. -/
private def totalJamesHopfFun (w : JamesReducedProduct X x₀) :
    JamesReducedProduct (FiltrationWedge X x₀) (filtrationWedgeBase X x₀) :=
  liftMonoidHom (totalJamesHopfStep x₀) totalJamesHopfStep_basepoint w 1

private theorem totalJamesHopfFun_one :
    totalJamesHopfFun (1 : JamesReducedProduct X x₀) = 1 := by
  rw [totalJamesHopfFun, map_one, Function.End.one_def, id]

private theorem totalJamesHopfFun_letter_mul (x : X) (w : JamesReducedProduct X x₀) :
    totalJamesHopfFun (letter x * w) = totalJamesHopfStep x₀ x (totalJamesHopfFun w) := by
  rw [totalJamesHopfFun, map_mul, liftMonoidHom_letter]
  -- The product of `Function.End` is by definition the composition of maps.
  rfl

private theorem continuous_totalJamesHopfFun_mk {S : CompHaus.{u}} {n : ℕ} (g : C(S, Fin n → X)) :
    Continuous fun s => totalJamesHopfFun (mk (g s) : JamesReducedProduct X x₀) := by
  induction n with
  | zero => simpa only [mk_fin_zero] using continuous_const
  | succ n ih =>
    have hhead : Continuous fun s => g s 0 := (continuous_apply 0).comp g.continuous
    have hw := ih ⟨fun s => Fin.tail (g s), g.continuous.finTail⟩
    have hmul := (continuous_map_prod (continuous_filtrationWedgeLetterMul (x₀ := x₀) hhead)
      fun s => filtrationWedgeLetterMul_base (g s 0)).comp (hw.prodMk continuous_id)
    have h (s : S) : (mk (g s) : JamesReducedProduct X x₀) =
        letter (g s 0) * mk (Fin.tail (g s)) := by
      rw [← mk_cons, Fin.cons_self_tail]
    simp only [h, totalJamesHopfFun_letter_mul]
    exact ((continuous_letter (continuous_filtrationWedgeLetter hhead)).mul_of_kContinuousMul
      hmul).mul_of_kContinuousMul hw

variable (x₀) in
/-- The **total James–Hopf map** `H : J X → J(⋁ᵣ J_(r+1) X / J_r X)`, sending a reduced word to the
word of all its nonempty subwords, a subword of length `r + 1` being read in the summand
`J_(r+1) X / J_r X`. The order of the subwords is that of the recursion
`TauCeti.JamesReducedProduct.totalJamesHopf_letter_mul`. -/
def totalJamesHopf : C(JamesReducedProduct X x₀,
    JamesReducedProduct (FiltrationWedge X x₀) (filtrationWedgeBase X x₀)) where
  toFun := totalJamesHopfFun
  continuous_toFun := continuous_iff.2 fun _ _ g => continuous_totalJamesHopfFun_mk g

/-- The empty word has no nonempty subwords. -/
@[simp]
theorem totalJamesHopf_one : totalJamesHopf x₀ (1 : JamesReducedProduct X x₀) = 1 :=
  totalJamesHopfFun_one

/-- **The recursion for the total James–Hopf map**, `H (x w) = [x] · (x ∧ H w) · H w`, where
`x ∧ H w` is the image of `H w` under the map induced by
`TauCeti.JamesReducedProduct.filtrationWedgeLetterMul`. For a letter `x` other than the
basepoint, the nonempty subwords of `x w` are `x`, the words `x v` for the nonempty subwords `v` of
`w`, and the nonempty subwords of `w`; for the basepoint, the first two factors are trivial. -/
theorem totalJamesHopf_letter_mul (x : X) (w : JamesReducedProduct X x₀) :
    totalJamesHopf x₀ (letter x * w) =
      letter (filtrationWedgeLetter x₀ x) *
        map (filtrationWedgeLetterMul x) (filtrationWedgeLetterMul_base x) (totalJamesHopf x₀ w) *
          totalJamesHopf x₀ w :=
  totalJamesHopfFun_letter_mul x w

/-- The total James–Hopf map sends the letter `x` to the letter `x`, read in the summand
`J₁ X / J₀ X`. -/
@[simp]
theorem totalJamesHopf_letter (x : X) :
    totalJamesHopf x₀ (letter x : JamesReducedProduct X x₀) =
      letter (filtrationWedgeLetter x₀ x) := by
  simpa using totalJamesHopf_letter_mul (x₀ := x₀) x 1

/-- The total James–Hopf map on a product of two letters. If neither is the basepoint, the nonempty
subwords of `x y` are `x`, `x y` and `y`. -/
theorem totalJamesHopf_letter_mul_letter (x y : X) :
    totalJamesHopf x₀ (letter x * letter y : JamesReducedProduct X x₀) =
      letter (filtrationWedgeLetter x₀ x) *
        letter (filtrationWedgeLetterMul x (filtrationWedgeLetter x₀ y)) *
          letter (filtrationWedgeLetter x₀ y) := by
  rw [totalJamesHopf_letter_mul, totalJamesHopf_letter, map_letter]

/-- A reduced word of length `n` has `2 ^ n - 1` nonempty subwords. -/
@[simp]
theorem length_totalJamesHopf (w : JamesReducedProduct X x₀) :
    length (totalJamesHopf x₀ w) = 2 ^ length w - 1 := by
  induction w using induction_on with
  | one => simp
  | letter_mul x hx w ih =>
    rw [totalJamesHopf_letter_mul, length_mul, length_mul, length_mul, length_letter_of_ne hx,
      length_letter_of_ne (mt filtrationWedgeLetter_eq_base_iff.1 hx),
      length_map _ _ fun _ => (filtrationWedgeLetterMul_eq_base_iff hx).1, ih, pow_add]
    have := Nat.one_le_two_pow (n := length w)
    omega

/-! ### The projections to the summands -/

/-- **The total James–Hopf map on the stages.** On `J_(r+1) X`, the total James–Hopf map followed by
the projection to the summand `J_(r+1) X / J_r X` is the collapse
`J_(r+1) X → J_(r+1) X / J_r X`, followed by the inclusion of the one-letter words. In particular
it is trivial on `J_r X`. -/
theorem map_proj_totalJamesHopf {r : ℕ} (w : filtration X x₀ (r + 1)) :
    map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)
        (totalJamesHopf x₀ (w : JamesReducedProduct X x₀)) =
      letter ((filtrationPair X x₀ r).ordinaryPairQuotientπ w) := by
  obtain ⟨w, hw⟩ := w
  induction w using induction_on generalizing r with
  | one =>
    rw [totalJamesHopf_one, map_one, eq_comm, letter_eq_one_iff,
      filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff]
    exact one_mem_filtration r
  | letter_mul x hx w ih =>
    have hw' : w ∈ filtration X x₀ r := by
      rw [mem_filtration_iff, length_mul, length_letter_of_ne hx] at hw
      rw [mem_filtration_iff]
      omega
    -- The subwords of `w` have length at most `r`, so they do not contribute.
    have hlast : map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r) (totalJamesHopf x₀ w) =
        1 := by
      rw [ih (filtration_monotone r.le_succ hw'), letter_eq_one_iff,
        filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff]
      exact hw'
    rw [totalJamesHopf_letter_mul, map_mul, map_mul, hlast, mul_one, map_letter,
      filtrationWedgeLetter_def, map_map]
    cases r with
    | zero =>
      -- Here `w` is empty, and the subword `x` is the whole word.
      obtain rfl : w = 1 := by simpa using hw'
      simp
    | succ r =>
      -- The subword `x` is too short; the subwords `x v` are handled by the induction hypothesis.
      rw [WedgeSum.proj_incl_of_ne r.succ_ne_zero.symm, letter_basepoint, one_mul]
      have h := congrArg (map (filtrationQuotientLetterMul x r)
        (filtrationQuotientLetterMul_basepoint x r)) (ih hw')
      have hπ : filtrationLetterMul x (r + 1) ⟨w, hw'⟩ = ⟨letter x * w, hw⟩ :=
        Subtype.ext (coe_filtrationLetterMul x _)
      rw [map_map, map_letter, filtrationQuotientLetterMul_π, hπ] at h
      refine Eq.trans ?_ h
      congr 2
      exact ContinuousMap.ext fun z => filtrationWedgeProj_succ_letterMul x r z

/-- The total James–Hopf map followed by the projection to `J_(r+1) X / J_r X` is trivial on
`J_r X`: a word of length at most `r` has no subword of length `r + 1`. -/
theorem map_proj_totalJamesHopf_eq_one {r : ℕ} {w : JamesReducedProduct X x₀}
    (hw : w ∈ filtration X x₀ r) :
    map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r) (totalJamesHopf x₀ w) = 1 := by
  rw [map_proj_totalJamesHopf ⟨w, filtration_monotone r.le_succ hw⟩, letter_eq_one_iff,
    filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff]
  exact hw

/-! ### Naturality -/

section Naturality

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)

/-- The map `⋁ᵣ J_(r+1) X / J_r X → ⋁ᵣ J_(r+1) Y / J_r Y` induced by a based map `f : X → Y`: on
each summand it applies `f` to the letters of a word. -/
def filtrationWedgeMap : C(FiltrationWedge X x₀, FiltrationWedge Y y₀) :=
  WedgeSum.lift (fun r => (filtrationWedgeIncl Y y₀ r).comp
      (TopPair.ordinaryPairQuotientMap (filtrationPairMap f hf r)).hom)
    (filtrationWedgeBase Y y₀) fun r => by simp

@[simp]
theorem filtrationWedgeMap_incl (r : ℕ) (z : (filtrationPair X x₀ r).ordinaryPairQuotient) :
    filtrationWedgeMap f hf (filtrationWedgeIncl X x₀ r z) =
      filtrationWedgeIncl Y y₀ r
        (TopPair.ordinaryPairQuotientMap (filtrationPairMap f hf r) z) := by
  rw [filtrationWedgeMap, WedgeSum.lift_incl, ContinuousMap.comp_apply]

@[simp]
theorem filtrationWedgeMap_base :
    filtrationWedgeMap f hf (filtrationWedgeBase X x₀) = filtrationWedgeBase Y y₀ :=
  WedgeSum.lift_base _ _ _

/-- The map induced by `f` commutes with the projections to the summands. -/
@[simp]
theorem filtrationWedgeProj_filtrationWedgeMap (r : ℕ) (z : FiltrationWedge X x₀) :
    filtrationWedgeProj Y y₀ r (filtrationWedgeMap f hf z) =
      TopPair.ordinaryPairQuotientMap (filtrationPairMap f hf r)
        (filtrationWedgeProj X x₀ r z) := by
  induction z using WedgeSum.ind with
  | base => simp
  | incl s z =>
    obtain rfl | h := eq_or_ne s r
    · simp
    · rw [filtrationWedgeMap_incl, WedgeSum.proj_incl_of_ne h, WedgeSum.proj_incl_of_ne h,
        TopPair.ordinaryPairQuotientMap_basepoint]

@[simp]
theorem filtrationWedgeMap_id :
    filtrationWedgeMap (.id X) (ContinuousMap.id_apply x₀) = .id (FiltrationWedge X x₀) := by
  refine ContinuousMap.ext fun z => ?_
  induction z using WedgeSum.ind with
  | base => simp
  | incl r z => simp

theorem filtrationWedgeMap_comp {Z : Type u} [TopologicalSpace Z] {z₀ : Z} (g : C(Y, Z))
    (hg : g y₀ = z₀) :
    filtrationWedgeMap (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) =
      (filtrationWedgeMap g hg).comp (filtrationWedgeMap f hf) := by
  refine ContinuousMap.ext fun z => ?_
  induction z using WedgeSum.ind with
  | base => simp
  | incl r z => simp [filtrationPairMap_comp f hf g hg]

@[simp]
theorem filtrationWedgeMap_letter (x : X) :
    filtrationWedgeMap f hf (filtrationWedgeLetter x₀ x) = filtrationWedgeLetter y₀ (f x) := by
  rw [filtrationWedgeLetter_def, filtrationWedgeMap_incl, filtrationWedgeLetter_def,
    TopPair.ordinaryPairQuotientπ_naturality_apply]
  congr 2
  exact (filtrationPairMap_fst_apply f hf 0 _).trans (Subtype.ext (by simp))

/-- The map induced by `f` carries multiplication by `x` to multiplication by `f x`. -/
theorem filtrationWedgeMap_letterMul (x : X) (z : FiltrationWedge X x₀) :
    filtrationWedgeMap f hf (filtrationWedgeLetterMul x z) =
      filtrationWedgeLetterMul (f x) (filtrationWedgeMap f hf z) := by
  induction z using WedgeSum.ind with
  | base => simp
  | incl r z =>
    obtain ⟨w, rfl⟩ := (filtrationPair X x₀ r).isQuotientMap_ordinaryPairQuotientπ.surjective z
    simp only [filtrationWedgeLetterMul_incl, filtrationWedgeMap_incl,
      filtrationQuotientLetterMul_π, TopPair.ordinaryPairQuotientπ_naturality_apply,
      filtrationPairMap_fst_apply]
    congr 2
    exact Subtype.ext (by simp)

/-- **Naturality of the total James–Hopf map** in based continuous maps `f : X → Y`. -/
theorem totalJamesHopf_map (w : JamesReducedProduct X x₀) :
    totalJamesHopf y₀ (map f hf w) =
      map (filtrationWedgeMap f hf) (filtrationWedgeMap_base f hf) (totalJamesHopf x₀ w) := by
  induction w using induction_on with
  | one => simp
  | letter_mul x _ w ih =>
    rw [map_mul, map_letter, totalJamesHopf_letter_mul, totalJamesHopf_letter_mul, ih, map_mul,
      map_mul, map_letter, filtrationWedgeMap_letter]
    congr 2
    simp only [map_map]
    congr 2
    exact ContinuousMap.ext fun z => (filtrationWedgeMap_letterMul f hf x z).symm

end Naturality

end JamesReducedProduct

end TauCeti
