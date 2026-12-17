/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CyclicCover.Norm
public import TauCeti.AlgebraicGeometry.CyclicCover.Point
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.RingTheory.Norm.Units
import Mathlib.RingTheory.Ideal.MonicSpan
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.RelNorm
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.Ideal.Norm.FittingIdeal
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# The x − T map for a cyclic cover

Suppose `y ^ n = f(x)` has Dedekind coordinate ring over a field, `f` is monic, and
`n` is odd and coprime to its degree. The homomorphism `xSubT` evaluates the monic
ideal norm generator at the class of `T` in `K[T]/(f)` on representatives away from
`y = 0`. Passing to units modulo nth powers makes the result independent of the
representative. The norm calculation in `TauCeti.AlgebraicGeometry.CyclicCover.Norm`
shows that the image has trivial norm on power classes
(`powerClassMap_normUnits_xSubT_eq_one`). The divisor and branch formulas are
`exists_xSubT_prod_mk0_zpow_eq` and `exists_xSubT_mk0_eq_powerClassHom_of_eq_span_pair`.

For divisors supported on affine `K`-rational points away from `y = 0`,
`exists_xSubT_prod_mk0_pointIdeal_zpow_eq` gives the factors `x(P) − T` in `K[T]/(f)` itself.

See E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
Math. Ann. 310 (1998), 447–471, Lemma 2.1 and Proposition 3.3.
-/

public section

open Polynomial AdjoinRoot
open scoped nonZeroDivisors

namespace TauCeti.CyclicCover

variable {K : Type*} [Field K] {n : ℕ} {f : K[X]}

section Ideals

variable [IsDedekindDomain (CoordinateRing K n f)]

/-- Every ideal class has a representative away from y = 0 with a monic norm generator
whose residue is a unit. -/
theorem _root_.ClassGroup.exists_mk0_eq_and_isCoprime_span_root_and_relNorm_eq_span [NeZero n]
    (c : ClassGroup (CoordinateRing K n f)) :
    ∃ (I : (Ideal (CoordinateRing K n f))⁰) (g : K[X]) (u : (AdjoinRoot f)ˣ),
      ClassGroup.mk0 I = c ∧ IsCoprime I.val (Ideal.span {root _}) ∧
      g.Monic ∧ Ideal.relNorm K[X] I.val = Ideal.span {g} ∧ ↑u = mk f g := by
  by_cases hy : (root _ : CoordinateRing K n f) = 0
  · have : IsPrincipalIdealRing (CoordinateRing K n f) := by
      apply IsPrincipalIdealRing.of_surjective (algebraMap K[X] _)
      intro x
      obtain ⟨a, ha⟩ := standardTameCover_exists_sub_algebraMap_mem_span_root (NeZero.ne n) x
      rw [hy, Ideal.span_singleton_zero, Ideal.mem_bot, sub_eq_zero] at ha
      exact ⟨a, ha.symm⟩
    have := isPrincipalIdealRing_iff_subsingleton_classGroup.mp
      (inferInstance : IsPrincipalIdealRing (CoordinateRing K n f))
    exact ⟨1, 1, 1, Subsingleton.elim _ _, by rw [Submonoid.coe_one]; exact isCoprime_one_left,
      monic_one, by simp, by simp⟩
  obtain ⟨I, hi, hcop⟩ := c.exists_mk0_eq_and_isCoprime (Ideal.span_singleton_eq_bot.not.mpr hy)
  obtain ⟨g, hm, hg⟩ := exists_monic_span (Ideal.relNorm K[X] I.val)
    (Ideal.relNorm_eq_bot_iff.not.mpr ((nonZeroDivisors.coe_ne_zero I).trans_eq Ideal.zero_eq_bot))
  obtain ⟨u, hu⟩ := hcop.isUnit_map_of_relNorm_le_span hg.le (mk f) mk_self
  exact ⟨I, g, u, hi, hcop, hm, hg, hu⟩

-- Evaluating on the inverse class lets us compare all representatives using one product.
private theorem exists_powerClass_eq_of_mk0_eq (hn : Odd n) (hf : f.Monic)
    (hc : n.Coprime f.natDegree) (c : ClassGroup (CoordinateRing K n f)) :
    haveI : NeZero n := ⟨hn.pos.ne'⟩
    ∃ w : powerClassQuotient (AdjoinRoot f)ˣ n,
      ∀ (J : (Ideal (CoordinateRing K n f))⁰) (q : K[X]) (v : (AdjoinRoot f)ˣ),
        ClassGroup.mk0 J = c → q.Monic → Ideal.relNorm K[X] J.val = Ideal.span {q} →
        ↑v = mk f q → w = powerClassHom _ n v := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨I, g, u, hi, -, hg, hI, hu⟩ :=
    c⁻¹.exists_mk0_eq_and_isCoprime_span_root_and_relNorm_eq_span
  refine ⟨(powerClassHom _ n u)⁻¹, ?_⟩
  intro J q v hj hq hJ hv
  subst c
  obtain ⟨a, -, ha⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hi
  apply inv_eq_iff_mul_eq_one.mpr
  rw [← map_mul, Units.powerClassHom_eq_one_iff_exists_pow, Units.val_mul, hu, hv, ← map_mul]
  obtain ⟨t, he⟩ := exists_mk_eq_smul_reduceModY_pow hn hf hc a (hg.mul hq) (by
    rw [← ha, map_mul, hI, hJ, Ideal.span_singleton_mul_span_singleton])
  exact ⟨t • reduceModY K n f a, he.symm⟩

/-- The x − T homomorphism from ideal classes of the affine cyclic cover to units of
`K[T]/(f)` modulo nth powers. If `g` is a monic generator of the norm of a nonzero ideal
`I` and `g(T)` is a unit, `xSubT` sends the class of `I` to the power class of `g(T)`
(see `xSubT_mk0`). -/
noncomputable def xSubT (hn : Odd n) (hf : f.Monic) (hc : n.Coprime f.natDegree) :
    ClassGroup (CoordinateRing K n f) →* powerClassQuotient (AdjoinRoot f)ˣ n :=
  MonoidHom.mk' (fun c ↦ (exists_powerClass_eq_of_mk0_eq hn hf hc c).choose) fun c d ↦ by
    have : NeZero n := ⟨hn.pos.ne'⟩
    obtain ⟨I, g, u, hi, -, hg, hI, hu⟩ :=
      c.exists_mk0_eq_and_isCoprime_span_root_and_relNorm_eq_span
    obtain ⟨J, q, v, hj, -, hq, hJ, hv⟩ :=
      d.exists_mk0_eq_and_isCoprime_span_root_and_relNorm_eq_span
    rw [(exists_powerClass_eq_of_mk0_eq hn hf hc c).choose_spec I g u hi hg hI hu,
      (exists_powerClass_eq_of_mk0_eq hn hf hc d).choose_spec J q v hj hq hJ hv, ← map_mul]
    refine (exists_powerClass_eq_of_mk0_eq hn hf hc (c * d)).choose_spec
      (I * J) (g * q) (u * v) (by rw [map_mul, hi, hj]) (hg.mul hq) ?_ ?_
    · rw [Submonoid.coe_mul, map_mul, hI, hJ, Ideal.span_singleton_mul_span_singleton]
    · rw [Units.val_mul, hu, hv, map_mul]

/-- Compute x − T by evaluating the monic norm generator at T. The unit hypothesis
allows any representative for which this evaluation is invertible. -/
theorem xSubT_mk0 (hn : Odd n) (hf : f.Monic) (hc : n.Coprime f.natDegree)
    (I : (Ideal (CoordinateRing K n f))⁰) {g : K[X]} {u : (AdjoinRoot f)ˣ}
    (hm : g.Monic)
    (hg : haveI : NeZero n := ⟨hn.pos.ne'⟩
          Ideal.relNorm K[X] I.val = Ideal.span {g}) (hu : ↑u = mk f g) :
    xSubT hn hf hc (ClassGroup.mk0 I) = powerClassHom _ n u := by
  rw [xSubT, MonoidHom.mk'_apply]
  exact (exists_powerClass_eq_of_mk0_eq hn hf hc _).choose_spec I g u rfl hm hg hu

/-- The image of x − T lies in the kernel of the norm on power classes. -/
@[simp]
theorem powerClassMap_normUnits_xSubT_eq_one (hn : Odd n) (hf : f.Monic)
    (hc : n.Coprime f.natDegree) (c : ClassGroup (CoordinateRing K n f)) :
    powerClassMap n (Algebra.normUnits K) (xSubT hn hf hc c) = 1 := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨I, g, u, rfl, -, hm, hg, hu⟩ :=
    c.exists_mk0_eq_and_isCoprime_span_root_and_relNorm_eq_span
  obtain ⟨q, hq, hI, ht⟩ := exists_monic_relNorm_eq_span_and_exists_pow_eq_norm_mk
    hn hf I.val
    (nonZeroDivisors.ne_zero I.property)
  have he := eq_of_monic_of_associated hm hq
    (Ideal.span_singleton_eq_span_singleton.mp (hg.symm.trans hI))
  have H := (Units.powerClassHom_eq_one_iff_exists_pow (k := n) (Algebra.normUnits K u)).mpr
    (by rw [Algebra.coe_normUnits, hu, he]; exact ht)
  rw [xSubT_mk0 hn hf hc I hm hg hu]
  simpa only [powerClassHom_apply, powerClassMap_mk] using H

/-- There are units `u i` of `K[T]/(f)` such that `xSubT` sends the class of the divisor
with multiplicities `m i` at the closed points `P i` away from `y = 0` to the power class
of `∏ i, u i ^ m i`. Let `q i` generate the contraction of `P i` to `K[X]` and let
`σ : K → E` map into a domain where each `q i` splits. Under the induced map
`K[T]/(f) → E[T]/(f^σ)`, the image of `u i` is the product of `x − T` over the roots `x`
of `(q i).map σ`, counted with multiplicity, raised to the residue degree of `P i` over
`(q i)`. -/
theorem exists_xSubT_prod_mk0_zpow_eq (hn : Odd n) (hf : f.Monic) (hc : n.Coprime f.natDegree)
    {ι : Type*} [Fintype ι] (P : ι → (Ideal (CoordinateRing K n f))⁰)
    (hP : ∀ i, (P i).val.IsPrime) (hy : ∀ i, IsCoprime (P i).val (Ideal.span {root _}))
    (q : ι → K[X]) (hp : ∀ i, (P i).val.under K[X] = Ideal.span {q i}) (m : ι → ℤ)
    {E : Type*} [CommRing E] [IsDomain E] (σ : K →+* E) (hs : ∀ i, ((q i).map σ).Splits) :
    ∃ u : ι → (AdjoinRoot f)ˣ,
      xSubT hn hf hc (∏ i, ClassGroup.mk0 (P i) ^ m i) = powerClassHom _ n (∏ i, u i ^ m i) ∧
      ∀ i, AdjoinRoot.map σ f (f.map σ) dvd_rfl (u i) =
        (((q i).map σ).roots.map fun x ↦ of _ x - root (f.map σ)).prod ^
          (P i).val.inertiaDeg K[X] := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  choose r hm hr hN using fun i ↦
    Ideal.exists_monic_span_under_and_relNorm_eq_span_pow_inertiaDeg K
      (nonZeroDivisors.coe_ne_zero (P i)) (hP i)
  choose v hv using fun i ↦ (hy i).isUnit_map_of_relNorm_le_span (hN i).le (mk f) mk_self
  refine ⟨fun i ↦ (((-1 : (AdjoinRoot f)ˣ) ^ ((q i).map σ).roots.card) ^
    (P i).val.inertiaDeg K[X]) ^ n * v i, ?_, fun i ↦ ?_⟩
  · rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_zpow, map_mul, map_pow, powerClassQuotient_pow_eq_one, one_mul,
      xSubT_mk0 hn hf hc _ ((hm i).pow _) (hN i) (hv i)]
  · -- Reversing all factors from T − x to x − T multiplies the product by (−1) ^ roots.card.
    have he := Multiset.prod_map_neg (((q i).map σ).roots.map fun x ↦
      root (f.map σ) - of (f.map σ) x)
    rw [Multiset.card_map, Multiset.map_map] at he
    simp only [Function.comp_def, neg_sub] at he
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, hv, Units.val_neg, Units.val_one]
    simp only [map_mul, map_pow, map_neg, map_one, map_mk]
    -- Move the nth power onto −1, where it gives −1 again since n is odd.
    rw [pow_right_comm _ _ n, pow_right_comm _ _ n, hn.neg_one_pow, he, mul_pow]
    -- After scalar extension, r i and q i are associates, so they have the same roots.
    have ha := (Ideal.span_singleton_eq_span_singleton.mp ((hr i).symm.trans (hp i))).map
      (mapRingHom σ)
    simp only [coe_mapRingHom] at ha
    have hu : (r i).map σ ≠ 0 := ((hm i).map σ).ne_zero
    have hs' := (hs i).of_dvd (ha.ne_zero_iff.mp hu) ha.dvd
    -- Evaluate the split monic polynomial r i at T as the product of T − x over these roots.
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq, hs'.eval₂_eq_prod_roots,
      ((hm i).map σ).leadingCoeff, map_one, one_mul, ha.roots_eq]

/-- Suppose the coordinate ring is Dedekind, `f` is monic and `n` is odd and coprime to
`f.natDegree`. For a finite family of `K`-rational points `(a i, b i)` on `y ^ n = f(x)`
with `b i ≠ 0` and integer multiplicities `m i`, x − T sends the product of their ideal
classes with these multiplicities to the class of `∏ i, (a i − T) ^ m i` modulo nth powers.
Each `a i − T` is a unit in `K[T]/(f)`. -/
theorem exists_xSubT_prod_mk0_pointIdeal_zpow_eq (hn : Odd n) (hf : f.Monic)
    (hc : n.Coprime f.natDegree) {ι : Type*} [Fintype ι] {a b : ι → K}
    (h : ∀ i, b i ^ n = f.eval (a i)) (hb : ∀ i, b i ≠ 0) (m : ι → ℤ) :
    ∃ u : ι → (AdjoinRoot f)ˣ,
      xSubT hn hf hc (∏ i, ClassGroup.mk0
        ⟨pointIdeal (h i), by simp [mem_nonZeroDivisors_iff_ne_zero]⟩ ^ m i) =
          powerClassHom _ n (∏ i, u i ^ m i) ∧
      ∀ i, ↑(u i) = of f (a i) - root f := by
  obtain ⟨u, hu, he⟩ := exists_xSubT_prod_mk0_zpow_eq hn hf hc
    (fun i ↦ ⟨pointIdeal (h i), by simp [mem_nonZeroDivisors_iff_ne_zero]⟩)
    (fun i ↦ inferInstance)
    (fun i ↦ by simp [hb i])
    (fun i ↦ X - C (a i)) (fun i ↦ by simp) m (RingHom.id K)
    (fun i ↦ by simpa only [Polynomial.map_id] using Splits.X_sub_C (a i))
  refine ⟨u, hu, fun i ↦ ?_⟩
  -- Cancel the change of coefficients along the identity, whose target is indexed by f.map id.
  apply (mapRingEquiv (RingEquiv.refl K) f _ (Associated.refl _)).injective
  rw [coe_mapRingEquiv, RingEquiv.toRingHom_refl, he i]
  simp

end Ideals

variable {g h : K[X]}

private theorem exists_mul_eq_principal_branch [IsDedekindDomain (CoordinateRing K n (g * h))]
    (hn : Odd n)
    (hq : h + g ^ (n - 1) ≠ 0)
    (I : (Ideal (CoordinateRing K n (g * h)))⁰) (hI : I.val = Ideal.span {of _ g, root _}) :
    haveI : NeZero n := ⟨hn.pos.ne'⟩
    ∃ J : (Ideal (CoordinateRing K n (g * h)))⁰, ClassGroup.mk0 I * ClassGroup.mk0 J = 1 ∧
      Ideal.relNorm K[X] J.val = Ideal.span {h + g ^ (n - 1)} := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have ha : Ideal.span {of _ (-g) - root _} ≤ I.val := by
    rw [hI, Ideal.span_singleton_le_iff_mem, map_neg]
    exact Ideal.sub_mem _ (Submodule.neg_mem _ (Ideal.subset_span (by simp)))
      (Ideal.subset_span (by simp))
  obtain ⟨J, hj⟩ := Ideal.dvd_iff_le.mpr ha
  have he : Ideal.relNorm K[X] (Ideal.span {of _ (-g) - root _} :
      Ideal (CoordinateRing K n (g * h))) = Ideal.span {g * (h + g ^ (n - 1))} := by
    rw [Ideal.relNorm_singleton, Algebra.intNorm_eq_norm, norm_algebraMap_sub_root
      (monic_X_pow_sub_C (g * h) (NeZero.ne n))]
    rw [← Ideal.span_singleton_neg (g * (h + g ^ (n - 1)))]
    congr 2
    rw [eval_sub, eval_pow, eval_X, eval_C, hn.neg_pow, mul_add, ← pow_succ',
      Nat.sub_add_cancel hn.pos]
    ring
  have hnI : Ideal.relNorm K[X] I.val = Ideal.span {g} := by
    rw [hI, relNorm_span_pair_eq_span_of_dvd (dvd_mul_right g h)]
  have hg : g ≠ 0 := by
    rw [ne_eq, ← Ideal.span_singleton_eq_bot, ← hnI]
    exact Ideal.relNorm_eq_bot_iff.not.mpr
      ((nonZeroDivisors.coe_ne_zero I).trans_eq Ideal.zero_eq_bot)
  have hjn : Ideal.relNorm K[X] J = Ideal.span {h + g ^ (n - 1)} := by
    rw [hj, map_mul, hnI, ← Ideal.span_singleton_mul_span_singleton] at he
    exact (Ideal.span_singleton_mul_right_inj hg).mp he
  have hj0 : J ≠ ⊥ := Ideal.relNorm_eq_bot_iff.not.mp
    (hjn.symm ▸ Ideal.span_singleton_eq_bot.not.mpr hq)
  refine ⟨⟨J, by rwa [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]⟩, ?_, ?_⟩
  · rw [← map_mul, ClassGroup.mk0_eq_one_iff, Submonoid.coe_mul, Subtype.coe_mk, ← hj]
    infer_instance
  rw [Subtype.coe_mk]
  exact hjn

/-- Schaefer's branch formula. If `f = g * h` with coprime monic factors, `xSubT` sends
the class of `(g, y)` to the power class of a unit of `K[T]/(f)` that equals the inverse
of `h` modulo `g` and equals `g` modulo `h`. -/
theorem exists_xSubT_mk0_eq_powerClassHom_of_eq_span_pair [IsDedekindDomain (CoordinateRing K n f)]
    (hn : Odd n) (hf : f.Monic) (hc : n.Coprime f.natDegree)
    (hfgh : f = g * h) (hg : g.Monic) (hgh : IsCoprime g h)
    (I : (Ideal (CoordinateRing K n f))⁰) (hI : I.val = Ideal.span {of _ g, root _}) :
    ∃ u : (AdjoinRoot f)ˣ,
      xSubT hn hf hc (ClassGroup.mk0 I) = powerClassHom _ n u ∧
      algHomOfDvd K f g (hfgh ▸ dvd_mul_right g h) ↑u * mk g h = 1 ∧
      algHomOfDvd K f h (hfgh ▸ dvd_mul_left h g) ↑u = mk h g := by
  subst hfgh
  have hh := hg.of_mul_monic_left hf
  obtain ⟨a, b, hab⟩ := id hgh
  have hb := mk_mul_mk_eq_one_of_add_mul_eq_one hab
  -- An explicit Chinese remainder representative with the required two residues.
  let r := g + b * b * h
  have hr : mk g r * mk g h = 1 := by
    simp only [r, map_add, map_mul, mk_self, zero_add]
    linear_combination (mk g b * mk g h + 1) * hb
  have hr' : mk h r = mk h g := by simp [r]
  have hu : IsUnit (mk (g * h) r) := by
    rw [isUnit_mk_iff_isCoprime, IsCoprime.mul_left_iff, ← isUnit_mk_iff_isCoprime,
      ← isUnit_mk_iff_isCoprime, hr']
    exact ⟨isUnit_iff_exists_inv.mpr ⟨_, hr⟩, isUnit_mk_iff_isCoprime.mpr hgh.symm⟩
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, ?_, by rw [hu, algHomOfDvd_mk, hr], by rw [hu, algHomOfDvd_mk, hr']⟩
  rcases (Nat.one_le_iff_ne_zero.mpr hn.pos.ne').eq_or_lt with rfl | hn'
  · exact Subsingleton.elim _ _
  have : NeZero n := ⟨hn.pos.ne'⟩
  -- The residual factor of (y + g) represents the inverse class.
  have hq : (h + g ^ (n - 1)).Monic := by
    apply hh.add_of_natDegree_ne (hg.pow _)
    intro he
    refine Nat.not_coprime_of_dvd_of_dvd hn' (dvd_refl n) ?_ hc
    rw [hg.natDegree_mul hh, he, hg.natDegree_pow, add_comm g.natDegree, ← add_one_mul,
      Nat.sub_add_cancel hn'.le]
    exact dvd_mul_right _ _
  obtain ⟨J, hij, hj⟩ := exists_mul_eq_principal_branch hn hq.ne_zero I hI
  have hv : IsUnit (mk (g * h) (h + g ^ (n - 1))) := by
    rw [isUnit_mk_iff_isCoprime, IsCoprime.mul_left_iff]
    constructor
    · obtain ⟨t, ht⟩ := dvd_pow_self g (Nat.sub_ne_zero_of_lt hn')
      rw [ht]
      exact hgh.add_mul_left_right t
    · simpa using (hgh.symm.pow_right (n := n - 1)).mul_add_left_right 1
  obtain ⟨v, hv⟩ := hv
  -- The product of the two representatives is (g + b h)^n modulo g h.
  have hi := congrArg (xSubT hn hf hc) hij
  rw [map_mul, xSubT_mk0 hn hf hc J hq hj hv, map_one] at hi
  rw [← mul_left_inj (powerClassHom _ n v), hi, eq_comm, ← map_mul]
  simp only [Units.powerClassHom_eq_one_iff_exists_pow, Units.val_mul, hu, hv, ← map_mul]
  refine ⟨mk _ (g + b * h), ?_⟩
  rw [← map_pow, mk_eq_mk]
  apply hgh.mul_dvd
  · rw [← mk_eq_zero]
    simp only [map_sub, map_pow, map_add, map_mul, mk_self, zero_add,
      zero_pow (Nat.sub_ne_zero_of_lt hn'), add_zero]
    rw [hb, one_pow, hr, sub_self]
  · rw [← mk_eq_zero]
    simp only [map_sub, map_pow, map_add, map_mul, mk_self, mul_zero, add_zero, zero_add]
    rw [hr', mul_pow_sub_one hn.pos.ne', sub_self]

end TauCeti.CyclicCover
