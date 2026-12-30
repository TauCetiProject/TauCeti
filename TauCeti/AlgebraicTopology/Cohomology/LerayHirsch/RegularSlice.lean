/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Regular
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Product
import TauCeti.AlgebraicTopology.Cohomology.Cup.Prod
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Regular classes on a product are detected on a slice

Let `k` be a commutative ring, let `X` be any space, and let `Y` be a path-connected space whose
homology with coefficients in `k` is free of finite rank in every degree. If a class
`c ∈ Hᵐ(X × Y; k)` restricts on one slice `X × {y}` to a regular element of the cohomology ring
`H*(X; k)`, then `c` is a regular element of `H*(X × Y; k)`
(`TopCat.isRegular_of_isRegular_singularCohomologyMap_slice`).

By the Leray–Hirsch theorem `H*(X × Y; k)` is a free module over `H*(X; k)` on the pullbacks of a
basis of `H*(Y; k)`. Filter it by the degree in `Y`. The class `c` is the pullback of its
restriction to the slice up to terms of positive degree in `Y`, so on the graded pieces of the
filtration the product with `c` is, up to sign, the product of each coefficient with that
restriction, and hence injective.

Atiyah and Bott use this to show that equivariant Euler classes over a fixed component `Y` of a
torus action, which are classes on `BT × Y`, are not zero divisors: the restriction to `BT × {y}` is
a product of weights.

The module `TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Regular` has a criterion of a different
kind, for bundles with fibre `CPᴺ`: there regularity is detected on a fibre, in a range of degrees.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society A 308 (1983), 523–615, §13 (the proof of Proposition 13.4).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4D.1 (Leray–Hirsch).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicTopology DirectSum

universe w u

namespace TopCat

variable {k : Type w} [CommRing k] {X Y : TopCat.{w}}

/-- The cohomology `Hⁿ(X; k)` with unit coefficients. -/
private abbrev H (k : Type w) [CommRing k] (X : TopCat.{w}) (n : ℕ) : ModuleCat.{w} k :=
  X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n

/-- The cup product `Hᵖ(X; k) × H^q(X; k) → Hⁿ(X; k)`. -/
private abbrev cup {p q n : ℕ} (h : p + q = n) (a : H k X p) (b : H k X q) : H k X n :=
  X.singularCup k (λ_ _).inv (λ_ _).hom p q n h a b

/-- The class `pr₁^* a ⌣ pr₂^* β` on `X × Y`. -/
private abbrev cross {q p n : ℕ} (h : q + p = n) (a : H k X q) (β : H k Y p) : H k (X ⊗ Y) n :=
  cup h (TopCat.singularCohomologyMap (fst X Y) q a) (TopCat.singularCohomologyMap (snd X Y) p β)

section Coordinates

variable {ι : ℕ → Type u} [∀ p, DecidableEq (ι p)]
  (b : ∀ p, Module.Basis (ι p) k
    (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p))
  [∀ p, Projective (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
    (𝟙_ (ModuleCat.{w} k))).obj Y)]
  (hF : ∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
    (𝟙_ (ModuleCat.{w} k))).obj Y))

/-- The coordinates of a class on `X × Y` over `H*(X; k)` for the basis `b` of `H*(Y; k)`. -/
private def coords (X : TopCat.{w}) (n : ℕ) : H k (X ⊗ Y) n ≃ₗ[k]
    ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1, H k X j.1.val.2 :=
  (lerayHirschProdEquiv X (fun p i ↦ b p i)
    (fun p _ ↦ ⟨(b p).linearIndependent, (b p).span_eq.ge⟩) fun p _ ↦ hF p).symm

private lemma coords_cross_basis {q p n : ℕ} (h : q + p = n) (a : H k X q) (i : ι p) :
    coords b hF X n (cross h a (b p i)) =
      DirectSum.of (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1 ↦
        (H k X j.1.val.2 : Type w)) ⟨⟨(p, q), (add_comm p q).trans h⟩, i⟩ a := by
  rw [coords, LinearEquiv.symm_apply_eq, lerayHirschProdEquiv_apply, ← lof_eq_of k, lerayHirsch_lof]

/-- The coordinate at `j` of the product of a fixed class `z` with a class `c`, as a linear function
of `c`. -/
private def coordCup {n m l : ℕ} (hl : n + m = l) (z : H k (X ⊗ Y) n)
    (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l}, ι pq.val.1) :
    H k (X ⊗ Y) m →ₗ[k] H k X j.1.val.2 :=
  DirectSum.component k _ _ j ∘ₗ (coords b hF X l).toLinearMap ∘ₗ
    (X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom n m l hl z

private lemma coordCup_apply {n m l : ℕ} (hl : n + m = l) (z : H k (X ⊗ Y) n)
    (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l}, ι pq.val.1) (c : H k (X ⊗ Y) m) :
    coordCup b hF hl z j c = coords b hF X l (cup hl z c) j := by
  simp only [coordCup, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← DirectSum.apply_eq_component]

/-- The coordinates of `pr₁^* a ⌣ pr₂^* β` vanish outside the degree of `β`. -/
private lemma coords_cross_of_ne {q p n : ℕ} (h : q + p = n) (a : H k X q) (β : H k Y p)
    (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1) (hj : j.1.val.1 ≠ p) :
    coords b hF X n (cross h a β) j = 0 := by
  -- The coordinate is linear in `β`, so it is enough to treat the basis.
  have hf : coordCup b hF h (TopCat.singularCohomologyMap (fst X Y) q a) j ∘ₗ
      (TopCat.singularCohomologyMap (snd X Y) p).hom = 0 := (b p).ext fun i ↦ by
    rw [LinearMap.comp_apply, coordCup_apply, LinearMap.zero_apply]
    exact (congrArg (· j) (coords_cross_basis b hF h a i)).trans
      (DirectSum.of_eq_of_ne _ _ _ fun he ↦ hj (by rw [he]))
  exact (coordCup_apply b hF h _ j _).symm.trans (LinearMap.congr_fun hf β)

omit [∀ p, DecidableEq (ι p)] in
include b hF in
/-- A class `c` on `X × Y` is the pullback of its restriction to a slice up to classes of positive
degree in `Y`. -/
private lemma sub_mem_span_cross [PathConnectedSpace Y] (y : Y) {m : ℕ} (c : H k (X ⊗ Y) m) :
    c - TopCat.singularCohomologyMap (fst X Y) m
        (TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m c) ∈
      Submodule.span k {z | ∃ (q p : ℕ) (h : q + p = m) (α : H k X q) (β : H k Y p),
        p ≠ 0 ∧ cross h α β = z} := by
  classical
  obtain ⟨x, rfl⟩ := (coords b hF X m).symm.surjective c
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, sub_zero, zero_mem]
  | add x x' hx hx' =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hx hx'
  | of j α =>
    obtain ⟨⟨⟨p, q⟩, h⟩, i⟩ := j
    have h' : q + p = m := (add_comm q p).trans h
    rw [← coords_cross_basis b hF h' α i, LinearEquiv.symm_apply_apply]
    -- The restriction of `pr₁^* α ⌣ pr₂^* b` to the slice over `y`.
    have hs : TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m (cross h' α (b p i)) =
        cup h' α (TopCat.singularCohomologyMap (TopCat.const y) p (b p i)) := by
      rw [cross, cup, ← singularCup_naturality]
      simp only [← ConcreteCategory.comp_apply, ← singularCohomologyMap_comp, lift_fst, lift_snd,
        singularCohomologyMap_id, ConcreteCategory.id_apply]
    by_cases hp : p = 0
    · subst hp
      have hm : q = m := by omega
      subst hm
      have hb := TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne y (b 0 i)
      have h0 : cross h' α (b 0 i) = TopCat.singularCohomologyMap (fst X Y) q
          (cup h' α (TopCat.singularCohomologyMap (TopCat.const y) 0 (b 0 i))) := by
        rw [TauCeti.singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul, cross, cup, hb]
        simp only [cup, map_smul, TauCeti.singularCohomologyMap_singularCohomologyZeroOne,
          singularCup_singularCohomologyZeroOne_right,
          TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne, smul_eq_mul, mul_one]
      rw [hs, ← h0, sub_self]
      exact zero_mem _
    · have hconst : (TopCat.const (X := X) y).hom = ContinuousMap.const X y :=
        ContinuousMap.ext fun _ ↦ TopCat.const_apply _ _
      have h0 : TopCat.singularCohomologyMap (TopCat.const (X := X) y) p (b p i) = 0 := by
        rw [singularCohomologyMap_eq_zero_of_nullhomotopic (f := TopCat.const (X := X) y)
          (hconst ▸ ContinuousMap.nullhomotopic_of_constant y) hp]
        simp
      rw [hs, h0, cup, map_zero, map_zero, sub_zero]
      exact Submodule.subset_span ⟨q, p, h', α, b p i, hp, rfl⟩

/-- The coordinates of degree at most `p` in `Y` of the product of `pr₁^* a ⌣ pr₂^* bᵢ`, for `bᵢ`
of degree `p`, with a class `c`: only the coordinate at `bᵢ` is nonzero, and it is the product of
`a` with the restriction of `c` to a slice, up to sign. -/
private lemma coords_cup_cross [PathConnectedSpace Y] (y : Y) {q p n m l s : ℕ}
    (h : q + p = n) (hl : n + m = l) (hs : q + m = s) (a : H k X q) (i : ι p)
    (c : H k (X ⊗ Y) m) (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l}, ι pq.val.1)
    (hj : j.1.val.1 ≤ p) :
    coords b hF X l (cup hl (cross h a (b p i)) c) j =
      ((-1 : ℤ) ^ (p * m)) • DirectSum.of (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l},
        ι pq.val.1 ↦ (H k X j.1.val.2 : Type w)) ⟨⟨(p, s), by omega⟩, i⟩
          (cup hs a (TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m c)) j := by
  -- Classes of positive degree in `Y` do not contribute in degrees at most `p`.
  have hr : ∀ r ∈ Submodule.span k {z | ∃ (q p : ℕ) (h : q + p = m) (α : H k X q) (β : H k Y p),
      p ≠ 0 ∧ cross h α β = z}, coords b hF X l (cup hl (cross h a (b p i)) r) j = 0 := by
    intro r hr
    rw [← coordCup_apply, ← LinearMap.mem_ker]
    refine Submodule.span_le.2 ?_ hr
    rintro _ ⟨q', p', h', α, β, hp', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, coordCup_apply, cup, cross, cross,
      singularCup_fst_snd_singularCup_fst_snd X Y h h' hl rfl rfl (by omega), map_zsmul,
      DirectSum.smul_apply, coords_cross_of_ne b hF _ _ _ _ (by omega), smul_zero]
  -- The product with the pullback of a class `e` on `X` is a product of coefficients.
  have he (e : H k X m) : cup hl (cross h a (b p i)) (TopCat.singularCohomologyMap (fst X Y) m e) =
      ((-1 : ℤ) ^ (p * m)) • cross (show s + p = l by omega) (cup hs a e) (b p i) := by
    have h1 := singularCup_fst_snd_singularCup_fst_snd X Y h (add_zero m) hl hs (add_zero p)
      (by omega) a (b p i) e (Y.singularCohomologyZeroOne (k := k))
    simpa only [cross, cup, TauCeti.singularCohomologyMap_singularCohomologyZeroOne,
      singularCup_singularCohomologyZeroOne_right] using h1
  have hc := hr _ (sub_mem_span_cross b hF y c)
  rw [cup, map_sub, map_sub, DirectSum.sub_apply, sub_eq_zero] at hc
  rw [cup, hc]
  refine (congrArg (fun z ↦ coords b hF X l z j) (he _)).trans ?_
  rw [map_zsmul, coords_cross_basis, DirectSum.smul_apply]

/-- The leading coefficient of a product. If the coordinates of a class of degree less than `p` in
`Y` vanish, then the coordinate at `b p i` of its product with `c` is, up to sign, the product of
its coordinate at `b p i` with the restriction of `c` to a slice. -/
private lemma coords_cup_symm [PathConnectedSpace Y] (y : Y) {q p n m l : ℕ} (h : p + q = n)
    (hl : n + m = l) (i : ι p) (c : H k (X ⊗ Y) m)
    (x : ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1, H k X j.1.val.2)
    (hx : ∀ j, j.1.val.1 < p → x j = 0) :
    coords b hF X l (cup hl ((coords b hF X n).symm x) c) ⟨⟨(p, q + m), by omega⟩, i⟩ =
      ((-1 : ℤ) ^ (p * m)) • cup rfl (x ⟨⟨(p, q), h⟩, i⟩)
        (TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m c) := by
  classical
  let J : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l}, ι pq.val.1 := ⟨⟨(p, q + m), by omega⟩, i⟩
  -- The coordinate at `J` of the product with `c`, as a linear function of the coordinates.
  let κ : (⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1, H k X j.1.val.2) →ₗ[k]
      H k X J.1.val.2 :=
    DirectSum.component k _ _ J ∘ₗ (coords b hF X l).toLinearMap ∘ₗ
      ((X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom n m l hl).flip c ∘ₗ
        (coords b hF X n).symm.toLinearMap
  have hκ_apply (z) : κ z = coords b hF X l (cup hl ((coords b hF X n).symm z) c) J := by
    simp only [κ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.flip_apply,
      ← DirectSum.apply_eq_component]
  have hκ (p' q' : ℕ) (h' : p' + q' = n) (i' : ι p') (a : H k X q') (hp : p ≤ p') :
      κ (DirectSum.of (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1 ↦
          (H k X j.1.val.2 : Type w)) ⟨⟨(p', q'), h'⟩, i'⟩ a) =
        ((-1 : ℤ) ^ (p' * m)) • DirectSum.of (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l},
          ι pq.val.1 ↦ (H k X j.1.val.2 : Type w)) ⟨⟨(p', q' + m), by omega⟩, i'⟩
            (cup rfl a (TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m c)) J := by
    rw [hκ_apply, ← coords_cross_basis b hF ((add_comm q' p').trans h'),
      LinearEquiv.symm_apply_apply]
    exact coords_cup_cross b hF y _ hl rfl a i' c J hp
  have hx' : κ x = κ (DirectSum.of _ ⟨⟨(p, q), h⟩, i⟩ (x ⟨⟨(p, q), h⟩, i⟩)) := by
    conv_lhs => rw [← DirectSum.sum_support_of x, map_sum]
    refine Finset.sum_eq_single _ (fun j _ hj ↦ ?_) fun hj ↦ ?_
    · obtain ⟨⟨⟨p', q'⟩, h'⟩, i'⟩ := j
      rcases lt_or_ge p' p with hlt | hge
      · rw [hx _ hlt, map_zero, map_zero]
      · rw [hκ p' q' h' i' _ hge, DirectSum.of_eq_of_ne _ _ _ fun hJ ↦ hj ?_, smul_zero]
        obtain rfl : p = p' := congrArg (fun j ↦ j.1.val.1) hJ
        obtain rfl : q = q' := by omega
        rw [eq_of_heq (Sigma.mk.inj_iff.1 hJ).2]
    · rw [DFinsupp.notMem_support_iff.1 hj, map_zero, map_zero]
  rw [← hκ_apply, hx', hκ p q h i _ le_rfl, DirectSum.of_eq_same]

end Coordinates

/-- **Regular classes on a product are detected on a slice.** Let `Y` be a path-connected space
whose homology with coefficients in `k` is free of finite rank in every degree, and let `X` be any
space. If the restriction of `c ∈ Hᵐ(X × Y; k)` to the slice `X × {y}` is a regular element of the
cohomology ring `H*(X; k)`, then `c` is a regular element of `H*(X × Y; k)`. -/
theorem isRegular_of_isRegular_singularCohomologyMap_slice [PathConnectedSpace Y]
    [∀ p, Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
      (𝟙_ (ModuleCat.{w} k))).obj Y)]
    [∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
      (𝟙_ (ModuleCat.{w} k))).obj Y)] (y : Y) {m : ℕ}
    (c : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m)
    (hc : IsRegular (DirectSum.of (fun n ↦
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) m
        (TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m c))) :
    IsRegular (DirectSum.of (fun n ↦
      ((X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        m c) := by
  classical
  have hfree (p : ℕ) := Y.free_singularCohomology_of_projective_homology_lt
    (R := 𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p fun _ _ ↦ inferInstance
  let b (p : ℕ) := Module.Free.chooseBasis k (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) p)
  -- `coords` takes the finiteness of the homology of `Y` as an explicit argument.
  have hF (p : ℕ) : Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
      (𝟙_ (ModuleCat.{w} k))).obj Y) := inferInstance
  rw [isRegular_of_singularCohomology_iff] at hc ⊢
  intro n l hl z hz
  obtain ⟨x, rfl⟩ := (coords b hF X n).symm.surjective z
  suffices h : ∀ p, ∀ j, j.1.val.1 = p → x j = 0 by
    rw [show x = 0 from DirectSum.ext fun j ↦ h _ j rfl, map_zero]
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rintro ⟨⟨⟨p, q⟩, h⟩, i⟩ rfl
    have hi := coords_cup_symm b hF y h hl i c x fun j hj ↦ ih _ hj j rfl
    rw [cup, hz, map_zero, DirectSum.zero_apply] at hi
    exact hc q _ rfl _ (((Int.isUnit_iff.2 (neg_one_pow_eq_or ℤ _)).smul_eq_zero).1 hi.symm)

end TopCat
