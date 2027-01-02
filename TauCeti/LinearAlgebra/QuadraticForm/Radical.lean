/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearMap.QuotKer
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.Logic.Function.Extend
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Radical API for quadratic forms

This file records basic properties of the radical of a quadratic form (such as its invariance under
negation and orthogonal products), the splitting of a form into its radical and quotient parts, and
general consequences of nondegeneracy, together with the two facts about the
quadratic form `x ↦ B x x` of a *symmetric* bilinear form `B` that a Clifford construction consumes:
its polar form is `2 • B`, and nondegeneracy passes from `B` to it as soon as `2` is invertible.

It also splits off the radical. The *regular part* of a quadratic map `Q` is the map
`Q.lift Q.radical le_rfl` that `Q` induces on the quotient by its radical. Over a field, `Q` is
isometric to the orthogonal sum of the zero form on its radical and its regular part, and any
splitting of `Q` as a zero form plus a map with trivial radical recovers both summands up to
isometry. This is the step that reduces the Witt decomposition of a possibly degenerate form to the
regular case.

## Main results

* `QuadraticMap.apply_eq_comp_extendByZero_of_mem_radical`: on a coordinate space, subtracting a
  radical vector with the same `k`-th coordinate moves a vector into the coordinate hyperplane
  `x k = 0` without changing the value.
* `QuadraticMap.radical_neg`: negating a quadratic map does not change its radical.
* `QuadraticMap.nondegenerate_neg`: negating a quadratic map does not change its nondegeneracy.
* `QuadraticMap.nondegenerate_polarBilin_neg_iff`, `QuadraticMap.bijective_polarBilin_neg_iff`:
  negating a quadratic map does not change whether its polar form is nondegenerate or bijective.
* `QuadraticMap.radical_smul`, `QuadraticMap.nondegenerate_smul_iff`: scaling a quadratic map by a
  unit does not change its radical or its nondegeneracy.
* `QuadraticMap.Equivalent.finrank_radical_eq_of_smul`,
  `QuadraticMap.Equivalent.nondegenerate_iff_of_smul`: similar quadratic maps have radicals of the
  same rank, and are nondegenerate together.
* `QuadraticMap.radical_prod_radical_le_radical_prod`: the product of two radicals lies in the
  radical of the orthogonal product, in every characteristic.
* `QuadraticMap.radical_prod_of_ker_polarBilin_le_radical`: the radical of a product is the
  product of the radicals when the first summand vanishes on its polar kernel. This includes a
  nonsingular first summand and, by `QuadraticMap.radical_prod`, the case of invertible two.
* `QuadraticMap.equivalent_zero_prod_iff`: two sums of a zero map and a map with trivial radical
  are isometric exactly when their zero summands are linearly equivalent and their other summands
  are isometric.
* `QuadraticMap.nondegenerate_prod_iff`: an orthogonal product is nondegenerate exactly when both
  factors are.
* `QuadraticMap.orthogonal_polarBilin_eq_radical_of_isCompl`: the polar orthogonal complement of
  a radical complement is the radical.
* `QuadraticMap.radical_restrict_eq_bot_of_isCompl_radical`: in every characteristic, a radical
  complement has trivial radical.
* `QuadraticMap.nondegenerate_restrict_of_isCompl_radical`: a radical complement is regular.
* `QuadraticMap.equivalent_of_isCompl_radical`: quadratic maps over a field with radicals of the
  same finite dimension are isometric when their restrictions to radical complements are.
* `QuadraticForm.exists_equivalent_zero_radical_prod`: a quadratic form splits
  as the zero form on its radical and a regular complement.
* `QuadraticMap.finrank_radical_eq_of_equivalent_zero_prod` and
  `QuadraticMap.finrank_zeroPart_eq_of_equivalent_zero_prod`: the zero summand in a decomposition
  into a zero map and a map with trivial radical has finrank equal to the radical.
* `QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot`: a quadratic map whose polar form has
  trivial kernel is nondegenerate.
* `QuadraticMap.nondegenerate_of_isCompl`: a quadratic map vanishing on a submodule complementary
  to another, which its polar form pairs perfectly, is nondegenerate.
* `QuadraticMap.polarBilin_restrict`: polarization commutes with restriction to a submodule.
* `QuadraticMap.Nondegenerate.isCompl_orthogonal`: a finite-dimensional subspace on which the
  form restricts nondegenerately is complementary to its polar orthogonal complement.
* `QuadraticMap.Nondegenerate.nondegenerate_restrict_orthogonal_of_sup_eq_top`: in every
  characteristic, if a submodule and its polar orthogonal complement span the module of a
  nondegenerate form, the form is nondegenerate on the complement.
* `QuadraticMap.Nondegenerate.nondegenerate_restrict_orthogonal`: in a regular quadratic space,
  the orthogonal complement of a finite-dimensional regular subspace is regular.
* `QuadraticMap.Nondegenerate.prod`: nondegeneracy passes to an orthogonal product.
* `TauCeti.nondegenerate_restrict_span_singleton`: a form restricts nondegenerately to the line
  spanned by a vector whose value is a non-zero-divisor, over a reduced ring.
* `QuadraticMap.Nondegenerate.ne_zero`: a nondegenerate quadratic map on a nontrivial module is
  nonzero.
* `QuadraticMap.Nondegenerate.polarBilin_ne_zero`: a nonzero vector has nonzero polar functional
  for a nondegenerate quadratic map when `2` is invertible.
* `QuadraticMap.Isometry.injective_of_radical_eq_bot`: an isometry out of a quadratic map with
  trivial radical is injective.
* `QuadraticMap.liftOfSurjective`: descent of a quadratic map along a surjective linear map whose
  kernel lies in the radical.
* `QuadraticMap.IsometryEquiv.restrictComplementLiftRadical`: the restriction to a complement of
  the radical is isometric to the descended form on the quotient.
* `QuadraticMap.IsometryEquiv.prodRadicalLiftOfIsCompl` and
  `QuadraticMap.IsometryEquiv.prodRadicalLift`: a quadratic map is isometric to the product of the
  zero form on its radical and the descended form on the quotient, given a complement or over a
  field, respectively.
* `QuadraticMap.exists_isUnit_of_ne_zero`: a nonzero quadratic form over a semifield has a vector of
  unit norm.
* `QuadraticMap.isUnit_apply_smul`: scaling a vector of unit norm by a unit preserves unit norm.
* `QuadraticMap.Nondegenerate.exists_isUnit`: the same conclusion for a nondegenerate form on a
  nontrivial vector space.
* `TauCeti.nondegenerate_of_span_singleton_eq_top`: a form on a line is nondegenerate when it is
  nonzero on a spanning vector.
* `QuadraticMap.Anisotropic.radical_eq_bot`: an anisotropic quadratic map has trivial radical.
* `QuadraticMap.Anisotropic.nondegenerate`: an anisotropic quadratic map is nondegenerate when
  `2` is invertible.
* `QuadraticForm.anisotropic_of_finrank_le_one`: a nondegenerate quadratic form on a space of
  dimension at most one is anisotropic.
* `LinearMap.BilinMap.polarBilin_toQuadraticMap_of_flip`: the polar form of the quadratic form of a
  symmetric bilinear form `B` is `2 • B`.
* `LinearMap.BilinForm.radical_toQuadraticMap`: the radical of the quadratic form of a symmetric
  bilinear form `B` equals the kernel of `B`.
* `LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff`,
  `LinearMap.BilinForm.Nondegenerate.toQuadraticMap`: over a ring in which `2` is invertible, a
  symmetric bilinear form is nondegenerate exactly when its quadratic form is.
* `QuadraticMap.radical_zero_prod`: the radical of the orthogonal sum of a zero form with `Q`.
* `QuadraticMap.radical_lift_radical`, `QuadraticMap.nondegenerate_lift_radical`: the regular
  part has trivial radical, so it is nondegenerate when `2` is invertible.
* `QuadraticMap.radical_lift`: on the quotient by a submodule of the radical, the radical is the
  image of the radical.
* `QuadraticMap.Equivalent.lift_radical`: isometric maps have isometric regular parts.
* `QuadraticMap.equivalent_lift_radical_of_equivalent_zero_prod`,
  `QuadraticMap.nonempty_linearEquiv_radical_of_equivalent_zero_prod`: in any splitting
  `Q ≅ 0 ⊥ Q'` with `Q'` of trivial radical, `Q'` is the regular part and the zero summand lives
  on a copy of the radical.
* `QuadraticMap.ker_polarBilin_le_radical_iff`, `QuadraticMap.radical_eq_ker_polarBilin_iff`,
  `QuadraticMap.ker_polarBilin_lift`, `QuadraticMap.nondegenerate_polarBilin_lift_ker_polarBilin`,
  `QuadraticMap.nondegenerate_of_nondegenerate_polarBilin`: characteristic-free descent of `Q` to
  `M ⧸ Q.polarBilin.ker` with nondegenerate polar map when `Q` vanishes on `Q.polarBilin.ker`.
* `QuadraticMap.polarQuotientBilin`, `QuadraticMap.nondegenerate_polarQuotientBilin`: the polar
  form always descends to `M ⧸ Q.polarBilin.ker`, where it is nondegenerate, even when `Q` itself
  does not descend; in characteristic two it is alternating
  (`QuadraticMap.isAlt_polarQuotientBilin`).
-/

public section

namespace QuadraticMap

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup P]
  [Module R M] [Module R P]

/-- A vector belongs to the radical precisely when the quadratic map vanishes on it and
its polar pairing with every vector vanishes. -/
theorem mem_radical_iff {Q : QuadraticMap R M P} {x : M} :
    x ∈ Q.radical ↔ Q x = 0 ∧ Q.polarBilin x = 0 := (Iff.rfl)

/-- On a coordinate space, subtracting from `x` a vector `e` of the radical with the same `k`-th
coordinate moves `x` into the coordinate hyperplane `x k = 0` without changing the value: `Q x` is
the value at `x - e` of the restriction of `Q` to that hyperplane. -/
theorem apply_eq_comp_extendByZero_of_mem_radical {ι : Type*} {Q : QuadraticMap R (ι → M) P}
    {e x : ι → M} (he : e ∈ Q.radical) {k : ι} (hk : e k = x k) :
    Q x = Q.comp (Function.ExtendByZero.linearMap R M (Subtype.val (p := (· ≠ k))))
      ((x - e) ∘ Subtype.val) := by
  have hext : Function.ExtendByZero.linearMap R M (Subtype.val (p := (· ≠ k)))
      ((x - e) ∘ Subtype.val) = x - e := by
    funext j
    rw [Function.ExtendByZero.linearMap_apply, Function.extend_comp_eq_of_forall_notMem_range]
    intro i hi
    obtain rfl : i = k := by simpa using hi
    rw [Pi.sub_apply, hk, sub_self, Pi.zero_apply]
  rw [QuadraticMap.comp_apply, hext, sub_eq_neg_add]
  exact ((mem_radical_iff'.mp (Q.radical.neg_mem he)).2 x).symm

/-- Polarization commutes with restricting a quadratic map to a submodule. -/
@[simp]
theorem polarBilin_restrict (Q : QuadraticMap R M P) (W : Submodule R M) :
    (Q.restrict W).polarBilin = Q.polarBilin.domRestrict₁₂ W W := by
  ext x y
  simp only [polarBilin_apply_apply, polar, restrict_apply,
    LinearMap.domRestrict₁₂_apply]
  rw [Submodule.coe_add]

/-- Negating a quadratic map does not change its radical. -/
@[simp]
theorem radical_neg (Q : QuadraticMap R M P) : (-Q).radical = Q.radical := by
  ext x
  simp only [QuadraticMap.mem_radical_iff', neg_apply, neg_eq_zero, neg_inj]

/-- Negating a quadratic map does not change its nondegeneracy. -/
@[simp]
theorem nondegenerate_neg (Q : QuadraticMap R M P) :
    (-Q).Nondegenerate ↔ Q.Nondegenerate := by
  have hpolar : (-Q).polarBilin = -Q.polarBilin := by
    ext x y
    exact polar_neg Q x y
  have hker : (-Q).polarBilin.ker = Q.polarBilin.ker := by rw [hpolar, LinearMap.ker_neg]
  constructor
  · rintro ⟨h, hrank⟩
    refine ⟨by simpa only [radical_neg] using h, hker.symm ▸ hrank⟩
  · rintro ⟨h, hrank⟩
    refine ⟨by simpa only [radical_neg] using h, hker ▸ hrank⟩

/-- The polar bilinear map of the negative of a quadratic map is nondegenerate if and only if that
of the quadratic map is. -/
@[simp]
theorem nondegenerate_polarBilin_neg_iff {Q : QuadraticMap R M P} :
    (-Q).polarBilin.Nondegenerate ↔ Q.polarBilin.Nondegenerate := by
  simp [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight, polar_neg]

/-- The polar bilinear map of the negative of a quadratic map is bijective if and only if that of
the quadratic map is. -/
@[simp]
theorem bijective_polarBilin_neg_iff {Q : QuadraticMap R M P} :
    Function.Bijective (-Q).polarBilin ↔ Function.Bijective Q.polarBilin := by
  have h : ⇑(-Q).polarBilin = Equiv.neg _ ∘ Q.polarBilin := by ext; simp [polar_neg]
  rw [h, Equiv.comp_bijective]

/-- Scaling a quadratic map by a unit does not change its radical. -/
@[simp]
theorem radical_smul {a : R} (ha : IsUnit a) (Q : QuadraticMap R M P) :
    (a • Q).radical = Q.radical := by
  ext x
  simp only [mem_radical_iff', smul_apply, ha.smul_eq_zero, ha.smul_left_cancel]

/-- Scaling a quadratic map by a unit does not change its nondegeneracy. -/
@[simp]
theorem nondegenerate_smul_iff {a : R} (ha : IsUnit a) (Q : QuadraticMap R M P) :
    (a • Q).Nondegenerate ↔ Q.Nondegenerate := by
  have hker : (a • Q).polarBilin.ker = Q.polarBilin.ker := by
    ext x
    simp only [polarBilin_smul, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.smul_apply,
      LinearMap.zero_apply, ha.smul_eq_zero]
  constructor
  · rintro ⟨h, hrank⟩
    exact ⟨radical_smul ha Q ▸ h, hker ▸ hrank⟩
  · rintro ⟨h, hrank⟩
    exact ⟨(radical_smul ha Q).symm ▸ h, hker.symm ▸ hrank⟩

variable {M' : Type*} [AddCommGroup M'] [Module R M']

/-- Similar quadratic maps have radicals of the same rank: if `c • Q` is isometric to `Q'` for a
unit `c`, then the radicals of `Q` and `Q'` have the same rank. -/
theorem Equivalent.finrank_radical_eq_of_smul {Q : QuadraticMap R M P} {Q' : QuadraticMap R M' P}
    {c : Rˣ} (h : ((c : R) • Q).Equivalent Q') :
    Module.finrank R Q.radical = Module.finrank R Q'.radical := by
  rw [← radical_smul c.isUnit Q]
  exact h.rank_radical_eq

/-- Similarity preserves nondegeneracy: if `c • Q` is isometric to `Q'` for a unit `c`, then `Q`
is nondegenerate exactly when `Q'` is. -/
theorem Equivalent.nondegenerate_iff_of_smul {Q : QuadraticMap R M P} {Q' : QuadraticMap R M' P}
    {c : Rˣ} (h : ((c : R) • Q).Equivalent Q') : Q.Nondegenerate ↔ Q'.Nondegenerate := by
  obtain ⟨e⟩ := h
  rw [← nondegenerate_smul_iff c.isUnit Q]
  exact e.nondegenerate_iff

/-- The product of the radicals of two quadratic maps lies in the radical of their orthogonal
product. The inclusion can be strict when two is not invertible: in characteristic two, `(1, 1)`
lies in the radical of `x² + y²` although `1` does not lie in the radical of `x²`. -/
theorem radical_prod_radical_le_radical_prod (Q : QuadraticMap R M P)
    (Q' : QuadraticMap R M' P) : Q.radical.prod Q'.radical ≤ (Q.prod Q').radical := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [SetLike.mem_coe, mem_radical_iff'] at hx hy
  rw [mem_radical_iff']
  exact ⟨by simp [hx.1, hy.1], fun n ↦ by simp [hx.2, hy.2]⟩

/-- If the first summand vanishes on its polar kernel, the radical of the orthogonal
sum is the product of the radicals, even in characteristic two. -/
theorem radical_prod_of_ker_polarBilin_le_radical (Q : QuadraticMap R M P)
    (S : QuadraticMap R M' P) (hQ : Q.polarBilin.ker ≤ Q.radical) :
    (Q.prod S).radical = Q.radical.prod S.radical := by
  refine le_antisymm ?_ (Q.radical_prod_radical_le_radical_prod S)
  rintro ⟨x, y⟩ h
  obtain ⟨hval, hpol⟩ := mem_radical_iff.mp h
  have hpair (v : M × M') := DFunLike.congr_fun hpol v
  have hx : x ∈ Q.radical := hQ <| LinearMap.ext fun z ↦ by
    simpa [polarBilin_apply_apply] using hpair (z, 0)
  refine ⟨hx, mem_radical_iff.mpr ⟨?_, LinearMap.ext fun z ↦ ?_⟩⟩
  · simpa [hx.1] using hval
  · simpa [polarBilin_apply_apply] using hpair (0, z)

/-- When the first summand has nondegenerate polar form, the radical of the product
comes entirely from the second summand. -/
theorem radical_prod_of_nondegenerate_polarBilin {Q : QuadraticMap R M P}
    (S : QuadraticMap R M' P) (hQ : Q.polarBilin.Nondegenerate) :
    (Q.prod S).radical = (⊥ : Submodule R M).prod S.radical := by
  have hker := LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ.1
  rw [radical_prod_of_ker_polarBilin_le_radical Q S (hker.le.trans bot_le),
    eq_bot_iff.mpr (Q.radical_le_ker_polarBilin.trans hker.le)]

/-- Adding a summand with nondegenerate polar form preserves and reflects triviality
of the quadratic radical. -/
theorem radical_prod_eq_bot_iff_of_nondegenerate_polarBilin {Q : QuadraticMap R M P}
    {S : QuadraticMap R M' P} (hQ : Q.polarBilin.Nondegenerate) :
    (Q.prod S).radical = ⊥ ↔ S.radical = ⊥ := by
  simp [radical_prod_of_nondegenerate_polarBilin S hQ, Submodule.prod_eq_bot_iff]

/-- The radical of an orthogonal product is the product of the two radicals when two is
invertible. -/
@[simp]
theorem radical_prod [Invertible (2 : R)] (Q : QuadraticMap R M P) (Q' : QuadraticMap R M' P) :
    (Q.prod Q').radical = Q.radical.prod Q'.radical :=
  radical_prod_of_ker_polarBilin_le_radical Q Q' radical_eq_ker_polarBilin.ge

/-- An orthogonal product is nondegenerate exactly when both factors are, when two is
invertible. -/
@[simp]
theorem nondegenerate_prod_iff [Invertible (2 : R)] {Q : QuadraticMap R M P}
    {Q' : QuadraticMap R M' P} :
    (Q.prod Q').Nondegenerate ↔ Q.Nondegenerate ∧ Q'.Nondegenerate := by
  simp only [nondegenerate_iff_radical_eq_bot, radical_prod, Submodule.prod_eq_bot_iff]

/-- A quadratic map whose polar form has trivial kernel is nondegenerate. -/
theorem nondegenerate_of_ker_polarBilin_eq_bot {Q : QuadraticMap R M P}
    (hker : Q.polarBilin.ker = ⊥) : Q.Nondegenerate := by
  refine ⟨le_antisymm (Q.radical_le_ker_polarBilin.trans hker.le) bot_le, ?_⟩
  rw [hker]
  nontriviality R
  simp only [rank_subsingleton', zero_le]

/-- A quadratic map vanishing on a submodule `B` complementary to a submodule `A` is nondegenerate
when its polar form pairs them perfectly: no nonzero vector of `A` is polar orthogonal to all of
`B`, and no nonzero vector of `B` is polar orthogonal to all of `A`. This holds in every
characteristic. -/
theorem nondegenerate_of_isCompl {Q : QuadraticMap R M P} {A B : Submodule R M}
    (hAB : IsCompl A B) (hB : Q.IsTotallyIsotropic B)
    (hAB_sep : ∀ a ∈ A, (∀ b ∈ B, polar Q a b = 0) → a = 0)
    (hBA_sep : ∀ b ∈ B, (∀ a ∈ A, polar Q a b = 0) → b = 0) : Q.Nondegenerate := by
  refine nondegenerate_of_ker_polarBilin_eq_bot (LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hAB.sup_eq_top ▸ Submodule.mem_top (x := x))
  have hx' (y : M) : polar Q (a + b) y = 0 := by
    simpa only [polarBilin_apply_apply, LinearMap.zero_apply] using LinearMap.congr_fun hx y
  have ha0 : a = 0 := hAB_sep a ha fun b' hb' ↦ by
    simpa only [polar_add_left, hB.polar_eq_zero hb hb', add_zero] using hx' b'
  have hb0 : b = 0 := hBA_sep b hb fun a' _ ↦ by
    simpa only [ha0, zero_add, polar_comm Q b a', polar_zero_left] using hx' a'
  simp [ha0, hb0]

/-- The polar orthogonal complement of a complement to the radical is the radical. -/
theorem orthogonal_polarBilin_eq_radical_of_isCompl [Invertible (2 : R)]
    (Q : QuadraticForm R M) {C : Submodule R M} (hC : IsCompl Q.radical C) :
    LinearMap.BilinForm.orthogonal Q.polarBilin C = Q.radical := by
  rw [radical_eq_ker_polarBilin] at hC ⊢
  exact Q.isSymm_polarBilin.isRefl.orthogonal_eq_ker_of_sup_eq_top hC.symm.sup_eq_top

/-- Restricting a quadratic form to a complement of its radical gives a nondegenerate form. -/
theorem nondegenerate_restrict_of_isCompl_radical [Invertible (2 : R)]
    (Q : QuadraticForm R M) {C : Submodule R M} (hC : IsCompl Q.radical C) :
    (Q.restrict C).Nondegenerate := by
  rw [← nondegenerate_polar_iff, polarBilin_restrict]
  apply LinearMap.IsSymm.nondegenerate_restrict_of_isCompl_ker
    (LinearMap.BilinForm.isSymm_iff.mp Q.isSymm_polarBilin)
  simpa only [← radical_eq_ker_polarBilin] using hC.symm

/-- The radical of the quadratic map induced on the quotient by a submodule `N` of the radical is
the image of the radical. -/
theorem radical_lift (Q : QuadraticMap R M P) {N : Submodule R M} (hN : N ≤ Q.radical) :
    (Q.lift N hN).radical = Q.radical.map N.mkQ := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    refine ⟨fun hx => ⟨m, ?_, rfl⟩, ?_⟩
    · obtain ⟨h0, hadd⟩ := mem_radical_iff'.mp hx
      exact mem_radical_iff'.mpr ⟨h0, fun n => by
        simpa only [← Submodule.Quotient.mk_add, lift_mk] using hadd (Submodule.Quotient.mk n)⟩
    · rintro ⟨m', hm', hmm'⟩
      rw [← hmm']
      obtain ⟨h0, hadd⟩ := mem_radical_iff'.mp hm'
      refine mem_radical_iff'.mpr ⟨h0, fun n => ?_⟩
      induction n using Submodule.Quotient.induction_on with
      | H n => simpa only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_add, lift_mk] using hadd n

/-- The quadratic map that `Q` induces on the quotient by its radical has trivial radical. -/
@[simp]
theorem radical_lift_radical (Q : QuadraticMap R M P) :
    (Q.lift Q.radical le_rfl).radical = ⊥ := by
  rw [radical_lift, Submodule.mkQ_map_self]

/-- **The quotient by the radical is nondegenerate.** When two is invertible, the form induced
on `M ⧸ Q.radical` has no radical: a class orthogonal to every class is represented by a vector
in `Q.radical`, hence is zero. This is the regular quotient used in the Witt decomposition of a
possibly degenerate form. -/
theorem nondegenerate_lift_radical [Invertible (2 : R)] (Q : QuadraticMap R M P) :
    (Q.lift Q.radical le_rfl).Nondegenerate := by
  rw [nondegenerate_iff_radical_eq_bot, radical_lift_radical]

/-- The polar kernel of `Q` lies in `Q.radical` if and only if `Q` vanishes on
`Q.polarBilin.ker`. -/
theorem ker_polarBilin_le_radical_iff {Q : QuadraticMap R M P} :
    Q.polarBilin.ker ≤ Q.radical ↔ Q.IsTotallyIsotropic Q.polarBilin.ker := by
  rw [isTotallyIsotropic_iff]
  exact ⟨fun h _ hx ↦ (h hx).1, fun h _ hx ↦ ⟨h _ hx, hx⟩⟩

/-- The radical of `Q` equals `Q.polarBilin.ker` if and only if `Q` vanishes on
`Q.polarBilin.ker`. -/
theorem radical_eq_ker_polarBilin_iff {Q : QuadraticMap R M P} :
    Q.radical = Q.polarBilin.ker ↔ Q.IsTotallyIsotropic Q.polarBilin.ker :=
  ⟨fun h ↦ ker_polarBilin_le_radical_iff.mp h.symm.le,
    fun h ↦ le_antisymm Q.radical_le_ker_polarBilin (ker_polarBilin_le_radical_iff.mpr h)⟩

/-- Polarization of `Q.lift N hN` on quotient classes agrees with polarization of `Q`. -/
@[simp]
theorem polar_lift_mk (Q : QuadraticMap R M P) {N : Submodule R M} (hN : N ≤ Q.radical)
    (x y : M) :
    polar (Q.lift N hN) (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = polar Q x y := by
  rw [polar, ← Submodule.Quotient.mk_add, lift_mk, lift_mk, lift_mk, polar]

/-- For any `N ≤ Q.radical`, the polar kernel of `Q.lift N hN` is the image of `Q.polarBilin.ker`
under the quotient projection `N.mkQ`. -/
theorem ker_polarBilin_lift (Q : QuadraticMap R M P) {N : Submodule R M} (hN : N ≤ Q.radical) :
    (Q.lift N hN).polarBilin.ker = Q.polarBilin.ker.map N.mkQ := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    simp only [LinearMap.mem_ker, Submodule.mem_map, Submodule.mkQ_apply]
    refine ⟨fun hx ↦ ⟨m, ?_, rfl⟩, fun ⟨m', hm', hmm'⟩ ↦ ?_⟩
    · ext y
      simpa [polarBilin_apply_apply] using LinearMap.congr_fun hx (Submodule.Quotient.mk y)
    · rw [← hmm']
      ext y
      simpa [polarBilin_apply_apply] using LinearMap.congr_fun hm' y

/-- When `Q.polarBilin.ker ≤ Q.radical`, the quadratic map descended to `M ⧸ Q.polarBilin.ker` has
trivial polar kernel. -/
@[simp]
theorem ker_polarBilin_lift_ker_polarBilin (Q : QuadraticMap R M P)
    (h : Q.polarBilin.ker ≤ Q.radical) :
    (Q.lift Q.polarBilin.ker h).polarBilin.ker = ⊥ := by
  rw [ker_polarBilin_lift, Submodule.mkQ_map_self]

/-- When `Q` vanishes on `Q.polarBilin.ker`, the quadratic map descended to `M ⧸ Q.polarBilin.ker`
has nondegenerate polar bilinear map. -/
theorem nondegenerate_polarBilin_lift_ker_polarBilin {Q : QuadraticMap R M P}
    (h : Q.polarBilin.ker ≤ Q.radical) :
    (Q.lift Q.polarBilin.ker h).polarBilin.Nondegenerate := by
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (Q.lift Q.polarBilin.ker h).isRefl_polarBilin,
    LinearMap.separatingLeft_iff_ker_eq_bot, ker_polarBilin_lift_ker_polarBilin]

/-- A quadratic map whose polar bilinear map is nondegenerate is itself nondegenerate. The
converse fails in characteristic two on odd-dimensional spaces. -/
theorem nondegenerate_of_nondegenerate_polarBilin {Q : QuadraticMap R M P}
    (hQ : Q.polarBilin.Nondegenerate) : Q.Nondegenerate :=
  nondegenerate_of_ker_polarBilin_eq_bot (LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ.1)

/-- The polar form of `Q` on the quotient of `M` by the kernel of `polarBilin Q`: the class of `x`
pairs with the class of `y` to `polar Q x y`. -/
noncomputable def polarQuotientBilin (Q : QuadraticMap R M P) :
    (M ⧸ LinearMap.ker (polarBilin Q)) →ₗ[R] (M ⧸ LinearMap.ker (polarBilin Q)) →ₗ[R] P :=
  LinearMap.IsRefl.liftQ₂ (polarBilin Q) _ (isRefl_polarBilin Q) le_rfl

/-- The induced polar form on classes. -/
@[simp]
theorem polarQuotientBilin_mk (Q : QuadraticMap R M P) (x y : M) :
    polarQuotientBilin Q (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = polar Q x y :=
  (rfl)

/-- The polar form on the quotient by the polar kernel has trivial left kernel. -/
theorem separatingLeft_polarQuotientBilin (Q : QuadraticMap R M P) :
    (polarQuotientBilin Q).SeparatingLeft :=
  (isRefl_polarBilin Q).separatingLeft_liftQ₂_ker

/-- The polar form on the quotient by the polar kernel is symmetric. -/
theorem polarQuotientBilin_comm (Q : QuadraticMap R M P) (x y : M ⧸ LinearMap.ker (polarBilin Q)) :
    polarQuotientBilin Q x y = polarQuotientBilin Q y x := by
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  rw [polarQuotientBilin_mk, polarQuotientBilin_mk, polar_comm]

/-- The polar form on the quotient by the polar kernel is reflexive. -/
theorem isRefl_polarQuotientBilin (Q : QuadraticMap R M P) : (polarQuotientBilin Q).IsRefl :=
  fun x y h ↦ by rwa [polarQuotientBilin_comm]

/-- The polar form on the quotient by the polar kernel is nondegenerate. -/
theorem nondegenerate_polarQuotientBilin (Q : QuadraticMap R M P) :
    (polarQuotientBilin Q).Nondegenerate :=
  (isRefl_polarQuotientBilin Q).nondegenerate_iff_separatingLeft.mpr
    (separatingLeft_polarQuotientBilin Q)

/-- In characteristic two, the polar form on the quotient by the polar kernel is alternating, so
its isometry group is a symplectic group. -/
theorem isAlt_polarQuotientBilin [CharP R 2] (Q : QuadraticMap R M P) :
    (polarQuotientBilin Q).IsAlt := by
  intro x
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  rw [polarQuotientBilin_mk, polar_self, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]

/-- **An isometry out of a quadratic map with trivial radical is injective.** Its kernel lies in the
radical: an element `x` killed by `f` has `Q₁ x = Q₂ 0 = 0` and `Q₁ (x + n) = Q₂ (f n) = Q₁ n`. -/
theorem Isometry.injective_of_radical_eq_bot {Q₁ : QuadraticMap R M P} {Q₂ : QuadraticMap R M' P}
    (f : Q₁.Isometry Q₂) (h : Q₁.radical = ⊥) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  have hmem : x ∈ Q₁.radical := mem_radical_iff'.2
    ⟨by rw [← f.map_app, hx, map_zero], fun n => by rw [← f.map_app, ← f.map_app, map_add, hx,
      zero_add]⟩
  simpa [h] using hmem

section QuotientRadicalIsometry

variable {N : Type*} [AddCommGroup N] [Module R N] {Q : QuadraticMap R M P}
  {S : QuadraticMap R N P}

/-- An isometry of quadratic maps descends to an isometry of their quotients by the radical. -/
noncomputable def IsometryEquiv.quotientRadical (e : Q.IsometryEquiv S) :
    (Q.lift Q.radical le_rfl).IsometryEquiv (S.lift S.radical le_rfl) where
  __ := Submodule.Quotient.equiv Q.radical S.radical e.toLinearEquiv e.map_radical
  map_app' x := by
    induction x using Submodule.Quotient.induction_on with
    | _ x => simp [Submodule.Quotient.equiv_apply, QuadraticMap.lift_mk]

/-- The quotient isometry sends the class of a vector to the class of its image. -/
@[simp]
theorem IsometryEquiv.quotientRadical_mk (e : Q.IsometryEquiv S) (x : M) :
    e.quotientRadical (Submodule.Quotient.mk x : M ⧸ Q.radical) =
      (Submodule.Quotient.mk (e x) : N ⧸ S.radical) := by
  dsimp [IsometryEquiv.quotientRadical]
  rfl

/-- Equivalent quadratic maps have equivalent quotients by their radicals. -/
theorem Equivalent.lift_radical (h : Q.Equivalent S) :
    (Q.lift Q.radical le_rfl).Equivalent (S.lift S.radical le_rfl) := by
  obtain ⟨e⟩ := h
  exact ⟨e.quotientRadical⟩

end QuotientRadicalIsometry

/-- A nonzero quadratic form over a semifield has a vector of unit norm. -/
theorem exists_isUnit_of_ne_zero {K V : Type*} [Semifield K] [AddCommMonoid V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q ≠ 0) : ∃ v, IsUnit (Q v) := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hQ
  exact ⟨v, isUnit_iff_ne_zero.mpr hv⟩

/-- Scaling a vector of unit norm by a unit preserves unit norm. -/
theorem isUnit_apply_smul {S N : Type*} [CommSemiring S] [AddCommMonoid N] [Module S N]
    {Q : QuadraticForm S N} {c : S} {v : N}
    (hc : IsUnit c) (hv : IsUnit (Q v)) : IsUnit (Q (c • v)) := by
  rw [QuadraticMap.map_smul]
  simpa [smul_eq_mul, mul_assoc] using (hc.mul (hc.mul hv))

section LiftOfSurjective

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- Descend a quadratic map along a surjective linear map whose kernel lies in its radical.

Mathlib's `QuadraticMap.lift` descends along the quotient by a submodule of the radical.  A
quotient is usually presented instead by a surjection onto a concrete group — reduction modulo `m`
onto `ZMod m`, say — and this is that formulation. -/
noncomputable def liftOfSurjective (Q : QuadraticMap R M P) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (h : LinearMap.ker f ≤ Q.radical) : QuadraticMap R N P :=
  (Q.lift (LinearMap.ker f) h).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap

/-- The descended quadratic map takes the original value on every representative. -/
@[simp]
theorem liftOfSurjective_apply (Q : QuadraticMap R M P) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (h : LinearMap.ker f ≤ Q.radical) (x : M) :
    liftOfSurjective Q f hf h (f x) = Q x := by
  rw [liftOfSurjective, QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply, QuadraticMap.lift_mk]

end LiftOfSurjective

section QuotientByRadical

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- The restriction of a quadratic map to a complement of its radical is isometric to the
quadratic map descended to the quotient by the radical. -/
noncomputable def IsometryEquiv.restrictComplementLiftRadical (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    (Q.restrict W).IsometryEquiv (Q.lift Q.radical le_rfl) where
  toLinearEquiv := (Q.radical.quotientEquivOfIsCompl W hW).symm
  map_app' x := by
    -- Expose the quotient equivalence hidden by the isometry-equivalence coercion.
    change Q.lift Q.radical le_rfl ((Q.radical.quotientEquivOfIsCompl W hW).symm x) = _
    have hx : (Q.radical.quotientEquivOfIsCompl W hW).symm x =
        (Submodule.Quotient.mk (x : M) : M ⧸ Q.radical) :=
      LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hW) x
    rw [hx, QuadraticMap.lift_mk, QuadraticMap.restrict_apply]

/-- The complement-to-quotient isometry sends a vector to its quotient class. -/
@[simp]
theorem IsometryEquiv.restrictComplementLiftRadical_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : W) :
    IsometryEquiv.restrictComplementLiftRadical Q W hW x =
      (Submodule.Quotient.mk (x : M) : M ⧸ Q.radical) :=
  LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hW) x

/-- The inverse complement-to-quotient isometry is the quotient equivalence. -/
@[simp]
theorem IsometryEquiv.restrictComplementLiftRadical_symm_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : M ⧸ Q.radical) :
    (IsometryEquiv.restrictComplementLiftRadical Q W hW).symm x =
      Q.radical.quotientEquivOfIsCompl W hW x := by
  rfl

/-- Restricting a quadratic map to a complement of its radical gives a map with trivial radical, in
every characteristic. -/
theorem radical_restrict_eq_bot_of_isCompl_radical (Q : QuadraticMap R M P) {C : Submodule R M}
    (hC : IsCompl Q.radical C) : (Q.restrict C).radical = ⊥ := by
  rw [← (IsometryEquiv.restrictComplementLiftRadical Q C hC).symm.map_radical,
    radical_lift_radical, Submodule.map_bot]

/-- The direct sum of a complement and the radical maps to their sum in the ambient module. -/
noncomputable def IsometryEquiv.restrictProdRadicalOfIsCompl (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    ((Q.restrict W).prod (0 : QuadraticMap R Q.radical P)).IsometryEquiv Q where
  toLinearEquiv := W.prodEquivOfIsCompl Q.radical hW.symm
  map_app' x := by
    -- Expose the sum map underlying the direct-sum equivalence.
    change Q (W.prodEquivOfIsCompl Q.radical hW.symm x) = _
    rw [Submodule.coe_prodEquivOfIsCompl', QuadraticMap.prod_apply,
      QuadraticMap.restrict_apply, add_comm,
      (QuadraticMap.mem_radical_iff'.mp x.2.property).2]
    simp

/-- The direct-sum isometry adds the complement and radical components. -/
@[simp]
theorem IsometryEquiv.restrictProdRadicalOfIsCompl_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : W × Q.radical) :
    IsometryEquiv.restrictProdRadicalOfIsCompl Q W hW x = (x.1 : M) + x.2 := by
  -- An `IsometryEquiv` coerces to its underlying `LinearEquiv`; expose that coercion to apply
  -- the public sum formula for `prodEquivOfIsCompl`.
  change W.prodEquivOfIsCompl Q.radical hW.symm x = _
  exact Submodule.coe_prodEquivOfIsCompl' (p := W) (q := Q.radical) hW.symm x

/-- The inverse direct-sum isometry extracts the complement and radical projections. -/
@[simp]
theorem IsometryEquiv.restrictProdRadicalOfIsCompl_symm_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : M) :
    (IsometryEquiv.restrictProdRadicalOfIsCompl Q W hW).symm x =
      (W.projectionOnto Q.radical hW.symm x, Q.radical.projectionOnto W hW x) := by
  -- The inverse isometry coerces to the inverse of its underlying `LinearEquiv`, so apply the
  -- public inverse formula for `prodEquivOfIsCompl` after exposing that coercion.
  change (W.prodEquivOfIsCompl Q.radical hW.symm).symm x = _
  exact Submodule.prodEquivOfIsCompl_symm_apply hW.symm x

/-- Given a complement to the radical, a quadratic map is isometric to the product of the zero
form on its radical and the descended form on the quotient. -/
noncomputable def IsometryEquiv.prodRadicalLiftOfIsCompl (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    ((0 : QuadraticMap R Q.radical P).prod (Q.lift Q.radical le_rfl)).IsometryEquiv Q :=
  ((QuadraticMap.IsometryEquiv.prodComm (0 : QuadraticMap R Q.radical P)
      (Q.lift Q.radical le_rfl)).trans
    ((IsometryEquiv.restrictComplementLiftRadical Q W hW).symm.prod
      (QuadraticMap.IsometryEquiv.refl (0 : QuadraticMap R Q.radical P)))).trans
    (IsometryEquiv.restrictProdRadicalOfIsCompl Q W hW)

/-- The decomposition maps a pair to its complement representative plus its radical component. -/
@[simp]
theorem IsometryEquiv.prodRadicalLiftOfIsCompl_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : Q.radical × M ⧸ Q.radical) :
    IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW x =
      (Q.radical.quotientEquivOfIsCompl W hW x.2 : M) + x.1 := by
  -- Composition and product of isometries coerce to composition and product of their underlying
  -- linear equivalences; expose this composite to use the application lemmas below.
  change IsometryEquiv.restrictProdRadicalOfIsCompl Q W hW
    ((IsometryEquiv.restrictComplementLiftRadical Q W hW).symm x.2, x.1) = _
  rw [IsometryEquiv.restrictProdRadicalOfIsCompl_apply,
    IsometryEquiv.restrictComplementLiftRadical_symm_apply]

/-- The decomposition sends a radical vector and zero quotient class to that vector. -/
theorem IsometryEquiv.prodRadicalLiftOfIsCompl_apply_radical (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : Q.radical) :
    IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW (x, 0) = x := by
  rw [IsometryEquiv.prodRadicalLiftOfIsCompl_apply]
  simp

/-- The quotient component of the image under the complement-based decomposition is the input
class. -/
theorem IsometryEquiv.prodRadicalLiftOfIsCompl_mkQ_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W)
    (x : Q.radical × M ⧸ Q.radical) :
    Submodule.Quotient.mk (IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW x) = x.2 := by
  rw [IsometryEquiv.prodRadicalLiftOfIsCompl_apply, add_comm]
  simp

/-- The quotient component of the inverse decomposition is the quotient class of its input. -/
theorem IsometryEquiv.prodRadicalLiftOfIsCompl_symm_apply_snd (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : M) :
    ((IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW).symm x).2 =
      Submodule.Quotient.mk x := by
  simpa using (IsometryEquiv.prodRadicalLiftOfIsCompl_mkQ_apply Q W hW
    ((IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW).symm x)).symm

/-- The inverse decomposition pairs the radical projection with the quotient class. -/
@[simp]
theorem IsometryEquiv.prodRadicalLiftOfIsCompl_symm_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : M) :
    (IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW).symm x =
      (Q.radical.projectionOnto W hW x, Submodule.Quotient.mk x) := by
  apply Prod.ext
  · have h := congrArg (Q.radical.projectionOnto W hW)
      ((IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW).apply_symm_apply x)
    simpa only [IsometryEquiv.prodRadicalLiftOfIsCompl_apply, map_add, zero_add,
      Submodule.projectionOnto_apply_right hW,
      Submodule.projectionOnto_apply_left hW] using h
  · exact IsometryEquiv.prodRadicalLiftOfIsCompl_symm_apply_snd Q W hW x

end QuotientByRadical

section QuotientByRadical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every quadratic map over a field splits as the zero form on its radical and the descended form
on the quotient by the radical. The complement used to construct the isometry is noncanonical. -/
noncomputable def IsometryEquiv.prodRadicalLift {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P) :
    ((0 : QuadraticMap K Q.radical P).prod (Q.lift Q.radical le_rfl)).IsometryEquiv Q :=
  IsometryEquiv.prodRadicalLiftOfIsCompl Q (Submodule.exists_isCompl Q.radical).choose
    (Submodule.exists_isCompl Q.radical).choose_spec

/-- The field-level decomposition maps a radical vector and zero quotient class to that vector. -/
@[simp]
theorem IsometryEquiv.prodRadicalLift_apply_radical {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P)
    (x : Q.radical) : IsometryEquiv.prodRadicalLift Q (x, 0) = x := by
  simp [IsometryEquiv.prodRadicalLift]

/-- The quotient component of the image under the field-level decomposition is the input class. -/
@[simp]
theorem IsometryEquiv.prodRadicalLift_mkQ_apply {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P)
    (x : Q.radical × V ⧸ Q.radical) :
    Submodule.Quotient.mk (IsometryEquiv.prodRadicalLift Q x) = x.2 := by
  simp [IsometryEquiv.prodRadicalLift]

/-- The quotient component of the inverse field-level decomposition is the quotient class. -/
theorem IsometryEquiv.prodRadicalLift_symm_apply_snd {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P) (x : V) :
    ((IsometryEquiv.prodRadicalLift Q).symm x).2 = Submodule.Quotient.mk x := by
  simpa using (IsometryEquiv.prodRadicalLift_mkQ_apply Q
    ((IsometryEquiv.prodRadicalLift Q).symm x)).symm

/-- The inverse field-level decomposition pairs the radical projection with the quotient class. -/
@[simp]
theorem IsometryEquiv.prodRadicalLift_symm_apply {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P) (x : V) :
    (IsometryEquiv.prodRadicalLift Q).symm x =
      ((Q.radical.projectionOnto (Submodule.exists_isCompl Q.radical).choose
        (Submodule.exists_isCompl Q.radical).choose_spec x), Submodule.Quotient.mk x) := by
  simp only [IsometryEquiv.prodRadicalLift,
    IsometryEquiv.prodRadicalLiftOfIsCompl_symm_apply]

/-- Two quadratic maps over a field whose radicals have the same finite dimension are isometric
as soon as their restrictions to complements of the radicals are isometric: each map is the
restriction to its complement plus the zero form on its radical. -/
theorem equivalent_of_isCompl_radical {V' P : Type*} [AddCommGroup V'] [Module K V']
    [AddCommGroup P] [Module K P] {Q₁ : QuadraticMap K V P} {Q₂ : QuadraticMap K V' P}
    [FiniteDimensional K Q₁.radical] [FiniteDimensional K Q₂.radical]
    {C₁ : Submodule K V} {C₂ : Submodule K V'} (hC₁ : IsCompl Q₁.radical C₁)
    (hC₂ : IsCompl Q₂.radical C₂)
    (hrad : Module.finrank K Q₁.radical = Module.finrank K Q₂.radical)
    (h : (Q₁.restrict C₁).Equivalent (Q₂.restrict C₂)) : Q₁.Equivalent Q₂ := by
  -- Zero forms on spaces of the same finite dimension are isometric.
  have hz : (0 : QuadraticMap K Q₁.radical P).Equivalent (0 : QuadraticMap K Q₂.radical P) :=
    ⟨{ toLinearEquiv := LinearEquiv.ofFinrankEq _ _ hrad, map_app' := by simp }⟩
  exact ⟨(IsometryEquiv.restrictProdRadicalOfIsCompl Q₁ C₁ hC₁).symm.trans
    ((h.prod hz).some.trans (IsometryEquiv.restrictProdRadicalOfIsCompl Q₂ C₂ hC₂))⟩

end QuotientByRadical

end QuadraticMap

namespace QuadraticMap.Nondegenerate

variable {R M M' P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup P] [Module R P]

/-- When two is invertible, the polar linear map of a nonzero vector is nonzero for a
nondegenerate quadratic map. -/
theorem polarBilin_ne_zero [Invertible (2 : R)] {Q : QuadraticMap R M P} {u : M}
    (hQ : Q.Nondegenerate) (hu : u ≠ 0) : Q.polarBilin u ≠ 0 :=
  fun h => hu ((nondegenerate_polar_iff.mpr hQ).1 u fun y => by rw [h, LinearMap.zero_apply])

/-- The orthogonal product of two nondegenerate quadratic maps is nondegenerate, when `2` is
invertible in the coefficient ring. -/
theorem prod [Invertible (2 : R)] {Q : QuadraticMap R M P} {Q' : QuadraticMap R M' P}
    (hQ : Q.Nondegenerate) (hQ' : Q'.Nondegenerate) : (Q.prod Q').Nondegenerate :=
  QuadraticMap.nondegenerate_prod_iff.2 ⟨hQ, hQ'⟩

/-- A nondegenerate quadratic map on a nontrivial module is nonzero. -/
theorem ne_zero [Nontrivial M] {Q : QuadraticMap R M P} (hQ : Q.Nondegenerate) : Q ≠ 0 := by
  intro hzero
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  apply hv
  have hm : v ∈ Q.radical := by
    rw [hzero, QuadraticMap.mem_radical_iff']
    simp
  rwa [hQ.radical_eq_bot, Submodule.mem_bot] at hm

/-- A nondegenerate quadratic form on a nontrivial vector space has a vector of nonzero norm. -/
theorem exists_isUnit {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) :
    ∃ v, IsUnit (Q v) := QuadraticMap.exists_isUnit_of_ne_zero hQ.ne_zero

/-- If a submodule and its polar orthogonal complement span the ambient module of a nondegenerate
quadratic form, the restriction to the orthogonal complement is nondegenerate, in every
characteristic. -/
theorem nondegenerate_restrict_orthogonal_of_sup_eq_top {Q : QuadraticForm R M}
    (hQ : Q.Nondegenerate) {S : Submodule R M}
    (hS : S ⊔ LinearMap.BilinForm.orthogonal Q.polarBilin S = ⊤) :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin S)).Nondegenerate := by
  set W := LinearMap.BilinForm.orthogonal Q.polarBilin S
  -- The polar form of the restriction to `W` has its kernel in that of `Q`: the kernel is
  -- `W ⊓ W^⊥`, and a vector orthogonal to both `S` and `W` is orthogonal to the whole module.
  have hker : (Q.restrict W).polarBilin.ker.map W.subtype ≤ Q.polarBilin.ker := by
    -- `LinearMap.BilinForm.restrict` is by definition `domRestrict₁₂` on the same submodule twice.
    have hres : (Q.restrict W).polarBilin = LinearMap.BilinForm.restrict Q.polarBilin W :=
      polarBilin_restrict Q W
    rw [hres, LinearMap.BilinForm.map_subtype_ker_restrict_eq_inf_orthogonal Q.isRefl_polarBilin W]
    have hflip : Q.polarBilin.flip = Q.polarBilin :=
      LinearMap.ext₂ fun x y ↦ polar_comm Q y x
    have h := Submodule.orthogonalBilin_sup (B := Q.polarBilin) S W
    rw [hS, Submodule.orthogonalBilin_top_eq_ker, hflip] at h
    simpa only [W, LinearMap.BilinForm.orthogonal] using h.ge
  refine ⟨eq_bot_iff.mpr fun v hv ↦ ?_, ?_⟩
  · have hv' := mem_radical_iff.mp hv
    have hrad : (v : M) ∈ Q.radical := mem_radical_iff.mpr
      ⟨by simpa only [restrict_apply] using hv'.1, LinearMap.mem_ker.mp <|
        hker (Submodule.mem_map_of_mem (LinearMap.mem_ker.mpr hv'.2))⟩
    simpa [hQ.radical_eq_bot] using hrad
  · rw [(Submodule.equivMapOfInjective _ W.subtype_injective _).rank_eq]
    exact (Submodule.rank_mono hker).trans hQ.rank_rad_polar_le

section Orthogonal

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {W : Submodule K V} [FiniteDimensional K W]

/-- A finite-dimensional subspace on which a quadratic form restricts nondegenerately is
complementary to its orthogonal complement, even in an infinite-dimensional ambient space. -/
theorem isCompl_orthogonal (hW : (Q.restrict W).Nondegenerate) :
    IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W) := by
  have hpolar := QuadraticMap.nondegenerate_polar_iff.mpr hW
  rw [QuadraticMap.polarBilin_restrict] at hpolar
  apply LinearMap.BilinForm.isCompl_orthogonal_of_restrict_bijective Q.polarBilin W
    (Q.isSymm_polarBilin.restrict W)
  have hinj := LinearMap.ker_eq_bot.mp (LinearMap.BilinForm.Nondegenerate.ker_eq_bot hpolar)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩

/-- In a regular quadratic space, the orthogonal complement of a finite-dimensional regular
subspace is regular, even when the ambient space is infinite-dimensional. -/
theorem nondegenerate_restrict_orthogonal (hQ : Q.Nondegenerate)
    (hW : (Q.restrict W).Nondegenerate) :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin W)).Nondegenerate :=
  hQ.nondegenerate_restrict_orthogonal_of_sup_eq_top hW.isCompl_orthogonal.sup_eq_top

end Orthogonal

end QuadraticMap.Nondegenerate

namespace QuadraticMap

variable {K : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For finite-dimensional `X`, the polar kernel on `Xᗮ` consists of the vectors in
`Xᗮ` that belong to the sum of `X` and the ambient polar kernel. -/
theorem ker_polarBilin_restrict_orthogonal (Q : QuadraticForm K V)
    (X : Submodule K V) [FiniteDimensional K X] :
    (Q.restrict (X.orthogonalBilin Q.polarBilin)).polarBilin.ker =
      (X ⊔ Q.polarBilin.ker).comap (X.orthogonalBilin Q.polarBilin).subtype := by
  rw [← X.orthogonalBilin_flip_orthogonalBilin Q.polarBilin, polarBilin_restrict]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.domRestrict₁₂_apply,
    LinearMap.zero_apply, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_orthogonalBilin, LinearMap.flip_apply, Subtype.forall]

/-- A nondegenerate quadratic space of dimension at least two has an anisotropic vector
orthogonal to any given anisotropic vector. -/
theorem exists_orthogonal_anisotropic [NeZero (2 : K)]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hrank : 2 ≤ Module.finrank K V) {y : V}
    (hy : Q y ≠ 0) : ∃ z : V, Q.IsOrtho z y ∧ Q z ≠ 0 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  let B : LinearMap.BilinForm K V := Q.polarBilin
  let W : Submodule K V := B.orthogonal (K ∙ y)
  have hB : B.Nondegenerate := (QuadraticMap.nondegenerate_polar_iff (Q := Q)).mpr hQ
  have hBsymm : B.IsSymm := Q.isSymm_polarBilin
  have hByy : B y y ≠ 0 := by
    simpa only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
      Nat.cast_ofNat] using mul_ne_zero (NeZero.ne (2 : K)) hy
  have hWnondeg : (B.restrict W).Nondegenerate :=
    B.restrict_nondegenerate_orthogonal_spanSingleton hB hBsymm.isRefl hByy
  have hWrank : 0 < Module.finrank K W := by
    dsimp only [W]
    rw [B.finrank_orthogonal hB]
    rw [finrank_span_singleton (fun h => hy (by simp [h]))]
    omega
  let _ : Nontrivial W := Module.nontrivial_of_finrank_pos hWrank
  obtain ⟨z, hz⟩ := LinearMap.BilinForm.exists_bilinForm_self_ne_zero
    hWnondeg.ne_zero (LinearMap.BilinForm.isSymm_iff.mp (hBsymm.restrict W))
  refine ⟨z, ?_, ?_⟩
  · apply QuadraticMap.isOrtho_polarBilin.mp
    simpa only [B, W, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm] using
      z.property y (Submodule.mem_span_singleton_self y)
  · have hz' : B (z : V) (z : V) ≠ 0 := by
      simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using hz
    simpa only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
      Nat.cast_ofNat, mul_ne_zero_iff_left (NeZero.ne (2 : K))] using hz'

/-- A nondegenerate quadratic space of dimension at least three has an anisotropic vector
orthogonal to any given vector, isotropic or not. -/
theorem exists_orthogonal_anisotropic_of_three_le_finrank [NeZero (2 : K)]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hrank : 3 ≤ Module.finrank K V) (y : V) :
    ∃ z : V, Q.IsOrtho z y ∧ Q z ≠ 0 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  let B : LinearMap.BilinForm K V := Q.polarBilin
  have hB : B.Nondegenerate := (QuadraticMap.nondegenerate_polar_iff (Q := Q)).mpr hQ
  by_contra! h
  -- Otherwise the complement `y^⊥` is totally isotropic, so it lies in `y^⊥⊥ = K ∙ y`.
  have hW : Q.IsTotallyIsotropic (B.orthogonal (K ∙ y)) :=
    QuadraticMap.isTotallyIsotropic_iff.mpr fun w hw ↦ h w
      (QuadraticMap.isOrtho_polarBilin.mp (hw y (Submodule.mem_span_singleton_self y))).symm
  have hle : B.orthogonal (K ∙ y) ≤ K ∙ y := by
    refine le_trans (fun w hw z hz ↦ ?_)
      (B.orthogonal_orthogonal hB Q.isSymm_polarBilin.isRefl (K ∙ y)).le
    exact hW.polar_eq_zero hz hw
  have hy := finrank_span_le_card (R := K) ({y} : Set V)
  have hmono := Submodule.finrank_mono hle
  rw [B.finrank_orthogonal hB] at hmono
  simp only [Set.toFinset_singleton, Finset.card_singleton] at hy
  omega

end QuadraticMap

namespace QuadraticMap.Anisotropic

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

/-- An anisotropic quadratic map has trivial radical. -/
theorem radical_eq_bot {Q : QuadraticMap R M P} (hQ : Q.Anisotropic) : Q.radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  exact hQ v (QuadraticMap.mem_radical_iff'.mp hv).1

/-- An anisotropic quadratic map is nondegenerate when `2` is invertible. -/
theorem nondegenerate [Invertible (2 : R)] {Q : QuadraticMap R M P}
    (hQ : Q.Anisotropic) : Q.Nondegenerate :=
  QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hQ.radical_eq_bot

end QuadraticMap.Anisotropic

namespace QuadraticForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A regular quadratic form on a space of dimension at most one is anisotropic. -/
theorem anisotropic_of_finrank_le_one (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hV : Module.finrank K V ≤ 1) : Q.Anisotropic := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hV
  intro x hx
  obtain ⟨c, rfl⟩ := hv x
  by_contra hc
  have hc0 : c ≠ 0 := fun h => hc (by simp [h])
  have hQv : Q v = 0 := by
    rw [QuadraticMap.map_smul] at hx
    simpa [hc0] using hx
  have hrad : c • v ∈ Q.radical := by
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨by simp [QuadraticMap.map_smul, hQv], fun n => ?_⟩
    obtain ⟨d, rfl⟩ := hv n
    simp [← add_smul, QuadraticMap.map_smul, hQv]
  rw [hQ.radical_eq_bot, Submodule.mem_bot] at hrad
  exact hc hrad

end QuadraticForm

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- **The polar form of the quadratic form of a symmetric bilinear form `B` is `2 • B`.** The polar
form is `B + B.flip`, so symmetry collapses it. -/
theorem BilinMap.polarBilin_toQuadraticMap_of_flip {B : LinearMap.BilinMap R M N}
    (hB : LinearMap.flip B = B) :
    QuadraticMap.polarBilin B.toQuadraticMap = (2 : R) • B := by
  rw [BilinMap.polarBilin_toQuadraticMap, hB, two_smul]

/-- The radical of the quadratic form of a symmetric bilinear form equals the kernel of the
bilinear form over a commutative ring in which `2` is invertible. -/
theorem BilinForm.radical_toQuadraticMap [Invertible (2 : R)] (B : LinearMap.BilinForm R M)
    (hB : B.IsSymm) :
    B.toQuadraticMap.radical = B.ker := by
  rw [QuadraticMap.radical_eq_ker_associated,
    QuadraticMap.associated_left_inverse (S := R) hB.eq]

/-- Over a ring in which `2` is invertible, a symmetric bilinear form is nondegenerate exactly
when its quadratic form is: the associated bilinear form of the quadratic form is the form itself.
-/
theorem BilinForm.nondegenerate_toQuadraticMap_iff [Invertible (2 : R)]
    {B : LinearMap.BilinForm R M} (hB : B.IsSymm) :
    B.toQuadraticMap.Nondegenerate ↔ B.Nondegenerate := by
  rw [← QuadraticMap.nondegenerate_associated_iff,
    QuadraticMap.associated_left_inverse' R (BilinForm.isSymm_iff_flip.1 hB)]

/-- **Nondegeneracy passes from a symmetric bilinear form to its quadratic form** over a ring in
which `2` is invertible. Some hypothesis on `2` is needed: a quadratic form is a finer invariant
than its polar form, and it is the bilinear form, not the polar form `2 • B`, that is assumed
nondegenerate here. -/
theorem BilinForm.Nondegenerate.toQuadraticMap [Invertible (2 : R)] {B : LinearMap.BilinForm R M}
    (hB : B.Nondegenerate) (hflip : LinearMap.flip B = B) :
    (BilinMap.toQuadraticMap B).Nondegenerate :=
  (nondegenerate_toQuadraticMap_iff (BilinForm.isSymm_iff_flip.2 hflip)).2 hB

end LinearMap

namespace TauCeti

variable {R V : Type*} [CommRing R] [IsDomain R] [Invertible (2 : R)] [AddCommGroup V]
  [Module R V]

/-- A form on a line spanned by a vector of nonzero value is nondegenerate. -/
theorem nondegenerate_of_span_singleton_eq_top {Q : QuadraticForm R V} {v : V}
    (hspan : Submodule.span R {v} = ⊤) (hv : Q v ≠ 0) : Q.Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
    LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨c, rfl⟩ := (Submodule.span_singleton_eq_top_iff R v).mp hspan z
  have hpolar : QuadraticMap.polar Q (c • v) v = 0 := by
    simpa using congrArg (fun L : V →ₗ[R] R => L v) hz
  rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_self] at hpolar
  have hc : c = 0 := by simpa [(isUnit_of_invertible (2 : R)).ne_zero, hv] using hpolar
  rw [hc, zero_smul]

omit [Invertible (2 : R)] in
/-- The form `x ↦ a x²` on `R` is nondegenerate for `a ≠ 0`. -/
theorem _root_.QuadraticMap.nondegenerate_smul_sq {a : R} (ha : a ≠ 0) :
    (a • QuadraticMap.sq : QuadraticForm R R).Nondegenerate := by
  refine ⟨eq_bot_iff.mpr fun x hx ↦ ?_, (Submodule.rank_le _).trans_eq (by simp)⟩
  have h := hx.1
  simpa [ha] using h

omit [IsDomain R] [Invertible (2 : R)] in
/-- Over a reduced ring, a quadratic form restricts nondegenerately to a line whose spanning
vector has non-zero-divisor value: on that line it is the form `t ↦ Q v * t²`. -/
theorem nondegenerate_restrict_span_singleton [IsReduced R] {Q : QuadraticForm R V} {v : V}
    (hv : IsRegular (Q v)) :
    (Q.restrict (R ∙ v)).Nondegenerate := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton R V v) := by
    refine (injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_
    have h := congrArg Q hc
    simp only [LinearMap.toSpanSingleton_apply, QuadraticMap.map_smul, map_zero] at h
    exact sq_eq_zero_iff.mp (hv.right (by simpa [pow_two] using h))
  have hsq : (Q v • QuadraticMap.sq : QuadraticForm R R).Nondegenerate := by
    refine ⟨eq_bot_iff.mpr (fun x hx ↦ ?_), ?_⟩
    · have h := hx.1
      exact sq_eq_zero_iff.mp (hv.left (by simpa [pow_two] using h))
    · refine (Submodule.rank_le _).trans_eq ?_
      rcases subsingleton_or_nontrivial R with hR | hR <;> have := hR <;> simp
  exact (QuadraticMap.IsometryEquiv.nondegenerate_iff
    { toLinearEquiv := (LinearEquiv.ofInjective _ hinj).trans
        (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range R V v).symm)
      map_app' := fun t ↦ by simp [QuadraticMap.map_smul, mul_comm] }).mp hsq

end TauCeti

/-! ### The regular part of a quadratic map -/

namespace QuadraticMap

section RegularPart

variable {R M N T P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup T] [Module R T] [AddCommGroup P] [Module R P]

/-- The radical of the orthogonal sum of a zero form with `Q` consists of the pairs whose second
component lies in the radical of `Q`. Unlike `QuadraticMap.radical_prod`, this needs no hypothesis
on `2`. -/
@[simp]
theorem radical_zero_prod (Q : QuadraticMap R N P) :
    ((0 : QuadraticMap R T P).prod Q).radical = (⊤ : Submodule R T).prod Q.radical := by
  ext ⟨t, x⟩
  simp [mem_radical_iff', Prod.forall]

/-- The regular part of `Q` is computed by any surjection `f` whose kernel is the radical of `Q` and
through which `Q` factors. -/
theorem equivalent_lift_radical_of_comp_eq (Q : QuadraticMap R M P) {Q' : QuadraticMap R N P}
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (hker : LinearMap.ker f = Q.radical)
    (hQ : Q'.comp f = Q) : (Q.lift Q.radical le_rfl).Equivalent Q' := by
  refine ⟨{ toLinearEquiv :=
              (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)
            map_app' := fun x => ?_ }⟩
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    simpa [LinearMap.quotKerEquivOfSurjective_apply_mk] using DFunLike.congr_fun hQ m

/-- **Uniqueness of the regular part.** If `Q` is isometric to the orthogonal sum of a zero form and
a quadratic map `Q'` with trivial radical, then `Q'` is isometric to the regular part of `Q`. -/
theorem equivalent_lift_radical_of_equivalent_zero_prod (Q : QuadraticMap R M P)
    {Q' : QuadraticMap R N P} (h : Q.Equivalent ((0 : QuadraticMap R T P).prod Q'))
    (hQ' : Q'.radical = ⊥) : (Q.lift Q.radical le_rfl).Equivalent Q' :=
  h.lift_radical.trans <| ((0 : QuadraticMap R T P).prod Q').equivalent_lift_radical_of_comp_eq
    (LinearMap.snd R T N) LinearMap.snd_surjective
    (by rw [radical_zero_prod, hQ', ← Submodule.comap_snd, Submodule.comap_bot])
    (by ext; simp)

/-- **Uniqueness of the totally isotropic part.** If `Q` is isometric to the orthogonal sum of the
zero form on `T` and a quadratic map with trivial radical, then `T` is linearly equivalent to the
radical of `Q`. -/
theorem nonempty_linearEquiv_radical_of_equivalent_zero_prod (Q : QuadraticMap R M P)
    {Q' : QuadraticMap R N P} (h : Q.Equivalent ((0 : QuadraticMap R T P).prod Q'))
    (hQ' : Q'.radical = ⊥) : Nonempty (T ≃ₗ[R] Q.radical) := by
  obtain ⟨e⟩ := h
  have hrad :
      LinearMap.range (LinearMap.inl R T N) = Q.radical.map e.toLinearEquiv.toLinearMap := by
    rw [LinearMap.range_inl, ← LinearMap.ker_snd, ← Submodule.comap_bot, Submodule.comap_snd, ← hQ',
      ← radical_zero_prod]
    exact e.map_radical.symm
  exact ⟨((LinearEquiv.ofInjective _ LinearMap.inl_injective).trans
    (LinearEquiv.ofEq _ _ hrad)).trans (e.toLinearEquiv.submoduleMap Q.radical).symm⟩

/-- Two orthogonal sums of a zero map and a quadratic map with trivial radical are isometric
exactly when their zero summands are linearly equivalent and their other summands are isometric. -/
theorem equivalent_zero_prod_iff {U : Type*} [AddCommGroup U] [Module R U]
    {Q : QuadraticMap R M P} {S : QuadraticMap R N P}
    (hQ : Q.radical = ⊥) (hS : S.radical = ⊥) :
    ((0 : QuadraticMap R T P).prod Q).Equivalent ((0 : QuadraticMap R U P).prod S) ↔
      Nonempty (T ≃ₗ[R] U) ∧ Q.Equivalent S := by
  constructor
  · intro h
    have hrefl := Equivalent.refl ((0 : QuadraticMap R T P).prod Q)
    obtain ⟨e⟩ := nonempty_linearEquiv_radical_of_equivalent_zero_prod _ hrefl hQ
    obtain ⟨f⟩ := nonempty_linearEquiv_radical_of_equivalent_zero_prod _ h hS
    refine ⟨⟨e.trans f.symm⟩, ?_⟩
    exact (equivalent_lift_radical_of_equivalent_zero_prod _ hrefl hQ).symm.trans
      (equivalent_lift_radical_of_equivalent_zero_prod _ h hS)
  · rintro ⟨⟨e⟩, h⟩
    have e₀ : (0 : QuadraticMap R T P).IsometryEquiv (0 : QuadraticMap R U P) :=
      { toLinearEquiv := e, map_app' := fun _ ↦ rfl }
    exact Equivalent.prod ⟨e₀⟩ h

/-- If a quadratic map is isometric to a zero map orthogonally summed with a map of trivial
radical, the finrank of its radical is the finrank of the zero summand. -/
theorem finrank_radical_eq_of_equivalent_zero_prod
    (Q : QuadraticMap R M P) (A : QuadraticMap R N P) (hA : A.radical = ⊥)
    (e : Q.Equivalent ((0 : QuadraticMap R T P).prod A)) :
    Module.finrank R Q.radical = Module.finrank R T :=
  (Q.nonempty_linearEquiv_radical_of_equivalent_zero_prod e hA).some.finrank_eq.symm

/-- The finranks of the zero summands agree whenever one quadratic map is isometric to two
orthogonal sums of a zero map and a map of trivial radical. -/
theorem finrank_zeroPart_eq_of_equivalent_zero_prod
    {N' T' : Type*} [AddCommGroup N'] [Module R N'] [AddCommGroup T'] [Module R T']
    (Q : QuadraticMap R M P) (A : QuadraticMap R N P) (B : QuadraticMap R N' P)
    (hA : A.radical = ⊥) (hB : B.radical = ⊥)
    (e : Q.Equivalent ((0 : QuadraticMap R T P).prod A))
    (e' : Q.Equivalent ((0 : QuadraticMap R T' P).prod B)) :
    Module.finrank R T = Module.finrank R T' := by
  rw [← finrank_radical_eq_of_equivalent_zero_prod Q A hA e,
    ← finrank_radical_eq_of_equivalent_zero_prod Q B hB e']

end RegularPart

end QuadraticMap

namespace QuadraticForm

section PerfectField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a perfect field the quadratic radical detects nondegeneracy, even in
characteristic two and in odd dimension. -/
theorem nondegenerate_iff_radical_eq_bot_of_perfectField [PerfectField K]
    (Q : QuadraticForm K V) : Q.Nondegenerate ↔ Q.radical = ⊥ := by
  by_cases h₂ : (2 : K) ≠ 0
  · let := invertibleOfNonzero h₂
    exact QuadraticMap.nondegenerate_iff_radical_eq_bot
  let : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (not_ne_iff.mp h₂)
  refine ⟨fun h ↦ h.radical_eq_bot, fun h ↦ ⟨h, ?_⟩⟩
  have hzero {v : V} (hv : v ∈ Q.polarBilin.ker) (hq : Q v = 0) : v = 0 :=
    (Submodule.eq_bot_iff _).mp h v (QuadraticMap.mem_radical_iff.mpr ⟨hq, LinearMap.mem_ker.mp hv⟩)
  by_cases hker : Q.polarBilin.ker = ⊥
  · rw [hker, rank_bot]
    exact zero_le_one
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hqv : Q v ≠ 0 := fun h ↦ hv₀ (hzero hv h)
  refine (rank_submodule_le_one_iff _).mpr ⟨v, hv, fun w hw ↦ ?_⟩
  obtain ⟨c, hc⟩ := surjective_frobenius K 2 (-Q w / Q v)
  have hc' : c * c * Q v = -Q w :=
    (eq_div_iff hqv).mp (by simpa [frobenius_def, pow_two] using hc)
  have hp : QuadraticMap.polar Q w (c • v) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hw) _
  have hwc := hzero (Q.polarBilin.ker.add_mem hw (Q.polarBilin.ker.smul_mem c hv))
  have heq : w + c • v = 0 := hwc (by
    simp [QuadraticMap.map_add, QuadraticMap.map_smul, hp, hc'])
  exact Submodule.mem_span_singleton.mpr ⟨-c, by simpa using (eq_neg_of_add_eq_zero_left heq).symm⟩

end PerfectField

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- Every quadratic form is an orthogonal sum of the zero form on its radical
and a nondegenerate restriction to a complementary subspace.

The complement argument follows Lam, *Introduction to Quadratic Forms over Fields*, Chapter I,
§4. -/
theorem exists_equivalent_zero_radical_prod
    {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) :
    ∃ C : Submodule K V, IsCompl Q.radical C ∧ (Q.restrict C).Nondegenerate ∧
      Q.Equivalent ((0 : QuadraticForm K Q.radical).prod (Q.restrict C)) := by
  obtain ⟨C, hC⟩ := Q.radical.exists_isCompl
  exact ⟨C, hC, Q.nondegenerate_restrict_of_isCompl_radical hC,
    ⟨(QuadraticMap.IsometryEquiv.restrictProdRadicalOfIsCompl Q C hC).symm.trans
      (QuadraticMap.IsometryEquiv.prodComm _ _)⟩⟩

end QuadraticForm
