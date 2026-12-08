/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# The cube law for line bundle classes on group schemes

Let `G` be a monoid object of `Over S`, for instance a group scheme over `S`, and let `c` be a
class of line bundles on `G`. Write `x^*c` for the pullback of `c` along a `T`-point `x : T ⟶ G`.
The class `c` satisfies the **cube law** (`LineBundleClass.CubeLaw`) if for every `T` over `S` and
all `T`-points `x`, `y`, `z`,
`(x y z)^*c · x^*c · y^*c · z^*c = (x y)^*c · (x z)^*c · (y z)^*c · 1^*c`;
additively, the normalized alternating sum of the pullbacks of `c` along the seven nonempty partial
sums of `x + y + z` vanishes. The theorem of the cube asserts that every class on an abelian scheme
satisfies the cube law. This file develops the consequences of the cube law that hold for every
monoid or group scheme, so that they apply to an abelian scheme once the cube theorem is known.

* The cube law is equivalent to the multiplicativity of the pairing
  `⟨x, y⟩_c = (x y)^*c · (x^*c)⁻¹ · (y^*c)⁻¹ · 1^*c` of `TauCeti.AlgebraicGeometry.LineBundleClass`
  in either variable (`LineBundleClass.cubeLaw_iff_pairing_mul_left`,
  `LineBundleClass.cubeLaw_iff_pairing_mul_right`), and to the single identity at the universal
  triple of points of `G ×ₛ G ×ₛ G` (`LineBundleClass.cubeLaw_iff_universal`).
* The classes satisfying the cube law form a subgroup containing the classes pulled back from `S`,
  and the cube law is preserved by pullback along homomorphisms.
* On a group scheme, translating `c` by a section of `G` does not change its pairing
  (`LineBundleClass.CubeLaw.pairing_pullback_leftTranslation`).
* **Integer multiplication.** On a group scheme, `(xⁿ)^*c = 1^*c · (x^*c / 1^*c)ⁿ ·
  ⟨x, x⟩_c^{n(n-1)/2}` for every integer `n` (`LineBundleClass.CubeLaw.pullback_zpow`). For the
  identity point and a class trivial along the unit section this is
  `[n]^*c = c^{n(n+1)/2} · ([−1]^*c)^{n(n−1)/2}`
  (`LineBundleClass.CubeLaw.pullback_zpow_id`); hence `[n]^*c = c^{n²}` for a symmetric class and
  `[n]^*c = cⁿ` for an antisymmetric one.

## References

* D. Mumford, *Abelian Varieties*, §6, Corollaries 2 to 4 of the theorem of the cube.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Theorem I.1.3.
* B. Conrad and T. Feng, notes on abelian varieties, Theorem 3.1.6 and its proof.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti

namespace AlgebraicGeometry

namespace LineBundleClass

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} {G : Over S}

section Monoid

variable [MonObj G]

/-- A line bundle class `c` on a monoid object `G` of `Over S` satisfies the **cube law** if
`(x y z)^*c · x^*c · y^*c · z^*c = (x y)^*c · (x z)^*c · (y z)^*c · 1^*c` for every `T` over `S`
and all `T`-points `x`, `y` and `z`. Additively, the normalized alternating sum of the pullbacks of
`c` along the seven nonempty partial sums of `x + y + z` vanishes. -/
def CubeLaw (c : LineBundleClass G.left) : Prop :=
  ∀ (T : Over S) (x y z : T ⟶ G),
    pullback (x * y * z).left c * pullback x.left c * pullback y.left c * pullback z.left c =
      pullback (x * y).left c * pullback (x * z).left c * pullback (y * z).left c *
        pullback (1 : T ⟶ G).left c

/-- Unfolding lemma for `LineBundleClass.CubeLaw`. -/
lemma cubeLaw_iff (c : LineBundleClass G.left) :
    CubeLaw c ↔ ∀ (T : Over S) (x y z : T ⟶ G),
      pullback (x * y * z).left c * pullback x.left c * pullback y.left c * pullback z.left c =
        pullback (x * y).left c * pullback (x * z).left c * pullback (y * z).left c *
          pullback (1 : T ⟶ G).left c :=
  Iff.rfl

/-- The cube law holds if and only if the pairing is multiplicative in its first variable:
`⟨x y, z⟩_c = ⟨x, z⟩_c · ⟨y, z⟩_c`. -/
theorem cubeLaw_iff_pairing_mul_left (c : LineBundleClass G.left) :
    CubeLaw c ↔ ∀ (T : Over S) (x y z : T ⟶ G),
      pairing c (x * y) z = pairing c x z * pairing c y z := by
  refine forall_congr' fun T ↦ forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun z ↦ ?_
  rw [pairing_eq_div, pairing_eq_div, pairing_eq_div, div_mul_div_comm,
    div_eq_div_iff_mul_eq_mul,
    ← mul_left_inj (pullback (1 : T ⟶ G).left c * pullback z.left c)]
  exact iff_of_eq (congrArg₂ _ (by ac_rfl) (by ac_rfl))

/-- The cube law holds if and only if the pairing is multiplicative in its second variable:
`⟨x, y z⟩_c = ⟨x, y⟩_c · ⟨x, z⟩_c`. -/
theorem cubeLaw_iff_pairing_mul_right (c : LineBundleClass G.left) :
    CubeLaw c ↔ ∀ (T : Over S) (x y z : T ⟶ G),
      pairing c x (y * z) = pairing c x y * pairing c x z := by
  refine forall_congr' fun T ↦ forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun z ↦ ?_
  rw [pairing_eq_div, pairing_eq_div, pairing_eq_div, ← _root_.mul_assoc x y z,
    div_mul_div_comm, div_eq_div_iff_mul_eq_mul,
    ← mul_left_inj (pullback (1 : T ⟶ G).left c * pullback x.left c)]
  exact iff_of_eq (congrArg₂ _ (by ac_rfl) (by ac_rfl))

/-- The cube law holds if and only if it holds for the three projections of `G ×ₛ G ×ₛ G`. -/
theorem cubeLaw_iff_universal (c : LineBundleClass G.left) :
    CubeLaw c ↔
      let x : (G ⊗ G) ⊗ G ⟶ G := fst _ _ ≫ fst _ _
      let y : (G ⊗ G) ⊗ G ⟶ G := fst _ _ ≫ snd _ _
      let z : (G ⊗ G) ⊗ G ⟶ G := snd _ _
      pullback (x * y * z).left c * pullback x.left c * pullback y.left c * pullback z.left c =
        pullback (x * y).left c * pullback (x * z).left c * pullback (y * z).left c *
          pullback (1 : (G ⊗ G) ⊗ G ⟶ G).left c := by
  refine ⟨fun hc ↦ hc _ _ _ _, fun h T x y z ↦ ?_⟩
  have hg := congrArg (pullback (CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift x y) z).left) h
  simp only [pullback_mul, pullback_comp, ← Over.comp_left, comp_mul, comp_one,
    lift_fst_assoc, lift_snd, lift_fst] at hg
  exact hg

namespace CubeLaw

variable {c d : LineBundleClass G.left}

/-- Under the cube law, the pairing is multiplicative in its first variable. -/
theorem pairing_mul_left (hc : CubeLaw c) {T : Over S} (x y z : T ⟶ G) :
    pairing c (x * y) z = pairing c x z * pairing c y z :=
  (cubeLaw_iff_pairing_mul_left c).mp hc T x y z

/-- Under the cube law, the pairing is multiplicative in its second variable. -/
theorem pairing_mul_right (hc : CubeLaw c) {T : Over S} (x y z : T ⟶ G) :
    pairing c x (y * z) = pairing c x y * pairing c x z :=
  (cubeLaw_iff_pairing_mul_right c).mp hc T x y z

/-- The trivial class satisfies the cube law. -/
lemma one : CubeLaw (1 : LineBundleClass G.left) := fun T x y z ↦ by
  simp only [pullback_one, _root_.mul_one]

/-- The product of two classes satisfying the cube law satisfies it. -/
lemma mul (hc : CubeLaw c) (hd : CubeLaw d) : CubeLaw (c * d) := by
  rw [cubeLaw_iff_pairing_mul_left] at hc hd ⊢
  intro T x y z
  simp only [pairing_mul, hc T x y z, hd T x y z]
  ac_rfl

/-- The inverse of a class satisfying the cube law satisfies it. -/
lemma inv (hc : CubeLaw c) : CubeLaw c⁻¹ := fun T x y z ↦ by
  simp only [pullback_inv, ← mul_inv, hc T x y z]

/-- A class pulled back from the base satisfies the cube law. -/
lemma pullback_hom (N : LineBundleClass S) : CubeLaw (pullback G.hom N) := fun T x y z ↦ by
  simp only [pullback_comp, Over.w]

/-- The cube law is preserved by pullback along a homomorphism of monoid objects. -/
lemma pullback_of_isMonHom {H : Over S} [MonObj H] (f : H ⟶ G) [IsMonHom f] (hc : CubeLaw c) :
    CubeLaw (LineBundleClass.pullback f.left c) := fun T x y z ↦ by
  have h := hc T (x ≫ f) (y ≫ f) (z ≫ f)
  simp only [← MonObj.mul_comp] at h
  simpa only [pullback_comp, ← Over.comp_left, MonObj.one_comp] using h

end CubeLaw

end Monoid

section Group

variable [GrpObj G] {c : LineBundleClass G.left}

namespace CubeLaw

/-- Under the cube law, translating `c` by a section `a` of `G` does not change its pairing:
`⟨x, y⟩_{t_a^*c} = ⟨x, y⟩_c`, where `t_a` is the left translation `g ↦ a g`. -/
theorem pairing_pullback_leftTranslation (hc : CubeLaw c) (a : 𝟙_ (Over S) ⟶ G) {T : Over S}
    (x y : T ⟶ G) :
    pairing (LineBundleClass.pullback (leftTranslation a).hom.left c) x y = pairing c x y := by
  have h := hc T (toUnit T ≫ a) x y
  rw [pairing_eq_div, pairing_eq_div, pullback_comp, pullback_comp, pullback_comp,
    pullback_comp, ← Over.comp_left, ← Over.comp_left, ← Over.comp_left, ← Over.comp_left,
    comp_leftTranslation_hom, comp_leftTranslation_hom, comp_leftTranslation_hom,
    comp_leftTranslation_hom, _root_.mul_one, ← _root_.mul_assoc (toUnit T ≫ a) x y,
    div_eq_div_iff_mul_eq_mul]
  exact (by ac_rfl : _ = _).trans (h.trans (by ac_rfl))

/-- Under the cube law, `⟨xⁿ, z⟩_c = ⟨x, z⟩_cⁿ` for every integer `n`. -/
theorem pairing_zpow_left (hc : CubeLaw c) {T : Over S} (x z : T ⟶ G) (n : ℤ) :
    pairing c (x ^ n) z = pairing c x z ^ n :=
  map_zpow (MonoidHom.mk' (fun w ↦ pairing c w z) fun w w' ↦ hc.pairing_mul_left w w' z) x n

/-- Under the cube law, `⟨x, zⁿ⟩_c = ⟨x, z⟩_cⁿ` for every integer `n`. -/
theorem pairing_zpow_right (hc : CubeLaw c) {T : Over S} (x z : T ⟶ G) (n : ℤ) :
    pairing c x (z ^ n) = pairing c x z ^ n :=
  map_zpow (MonoidHom.mk' (fun w ↦ pairing c x w) fun w w' ↦ hc.pairing_mul_right x w w') z n

/-- Under the cube law, the pairing of a point with itself is
`⟨x, x⟩_c = x^*c · (x⁻¹)^*c / (1^*c)²`. -/
theorem pairing_self (hc : CubeLaw c) {T : Over S} (x : T ⟶ G) :
    pairing c x x = pullback x.left c * pullback x⁻¹.left c / pullback (1 : T ⟶ G).left c ^ 2 := by
  have h := hc.pairing_zpow_right x x (-1)
  rw [zpow_neg_one, zpow_neg_one, pairing_eq_div, mul_inv_cancel] at h
  rw [← inv_inv (pairing c x x), ← h]
  apply Additive.ofMul.injective
  simp only [ofMul_inv, ofMul_div, ofMul_mul, ofMul_pow]
  abel

/-- **Integer multiplication under the cube law.** For a `T`-point `x` of a group scheme and every
integer `n`, `(xⁿ)^*c = 1^*c · (x^*c / 1^*c)ⁿ · ⟨x, x⟩_c^{n(n-1)/2}`. -/
theorem pullback_zpow (hc : CubeLaw c) {T : Over S} (x : T ⟶ G) (n : ℤ) :
    pullback (x ^ n).left c = pullback (1 : T ⟶ G).left c *
      (pullback x.left c / pullback (1 : T ⟶ G).left c) ^ n *
        pairing c x x ^ (n * (n - 1) / 2) := by
  set e := pullback (1 : T ⟶ G).left c
  set b := pullback x.left c / e
  set P := pairing c x x
  -- The recurrence `(x^{m+1})^*c = (x^m)^*c · b · P^m` is `⟨x^m, x⟩_c = P^m`.
  have hrec (m : ℤ) : pullback (x ^ (m + 1)).left c = pullback (x ^ m).left c * b * P ^ m := by
    have h := hc.pairing_zpow_left x x m
    rw [pairing_eq_div, ← zpow_add_one] at h
    rw [← h]
    apply Additive.ofMul.injective
    simp only [b, ofMul_div, ofMul_mul]
    abel
  -- The exponent of `P` satisfies `(m + 1) m / 2 = m (m - 1) / 2 + m`.
  have hexp (m : ℤ) : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
    rw [show (m + 1) * (m + 1 - 1) = m * (m - 1) + m * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  have hstep (m : ℤ) : pullback (x ^ m).left c = e * b ^ m * P ^ (m * (m - 1) / 2) ↔
      pullback (x ^ (m + 1)).left c = e * b ^ (m + 1) * P ^ ((m + 1) * (m + 1 - 1) / 2) := by
    rw [hrec, hexp, zpow_add_one, zpow_add, ← mul_left_inj (b * P ^ m)]
    exact iff_of_eq (congrArg₂ _ (by ac_rfl) (by ac_rfl))
  induction n using Int.induction_on with
  | zero => simp [e]
  | succ i ih => exact (hstep i).mp ih
  | pred i ih => exact (hstep (-(i : ℤ) - 1)).mpr (by rwa [sub_add_cancel])

/-- **Integer multiplication for a rigidified class.** If `c` satisfies the cube law and is trivial
along the unit section, then `[n]^*c = c^{n(n+1)/2} · ([−1]^*c)^{n(n−1)/2}` for every integer `n`,
where `[n] = (𝟙 G)ⁿ` and `[−1] = ι` is the inverse. -/
theorem pullback_zpow_id (hc : CubeLaw c) (he : pullback η[G].left c = 1) (n : ℤ) :
    pullback (𝟙 G ^ n).left c =
      c ^ (n * (n + 1) / 2) * pullback ι[G].left c ^ (n * (n - 1) / 2) := by
  have h1 : pullback (1 : G ⟶ G).left c = 1 := by
    rw [Hom.one_def, Over.comp_left, ← pullback_comp, he, pullback_one]
  have hinv : (𝟙 G)⁻¹ = ι[G] := by rw [Hom.inv_def, Category.id_comp]
  have hexp : n * (n + 1) / 2 = n + n * (n - 1) / 2 := by
    rw [show n * (n + 1) = n * (n - 1) + n * 2 by ring, Int.add_mul_ediv_right _ _ two_ne_zero,
      add_comm]
  rw [hc.pullback_zpow, hc.pairing_self, h1, hinv, Over.id_left, pullback_id, hexp, zpow_add]
  simp only [one_pow, div_one, _root_.one_mul, mul_zpow, _root_.mul_assoc]

/-- Under the cube law, a symmetric class trivial along the unit section satisfies
`[n]^*c = c^{n²}`. -/
theorem pullback_zpow_id_eq_zpow_sq (hc : CubeLaw c) (he : pullback η[G].left c = 1)
    (hsymm : pullback ι[G].left c = c) (n : ℤ) :
    pullback (𝟙 G ^ n).left c = c ^ (n ^ 2) := by
  have hexp : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
    rw [show n * (n + 1) = n * (n - 1) + n * 2 by ring, Int.add_mul_ediv_right _ _ two_ne_zero]
    have := Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd
    linear_combination this
  rw [hc.pullback_zpow_id he, hsymm, ← zpow_add, hexp]

/-- Under the cube law, an antisymmetric class trivial along the unit section satisfies
`[n]^*c = cⁿ`. -/
theorem pullback_zpow_id_eq_zpow (hc : CubeLaw c) (he : pullback η[G].left c = 1)
    (hanti : pullback ι[G].left c = c⁻¹) (n : ℤ) :
    pullback (𝟙 G ^ n).left c = c ^ n := by
  have hexp : n * (n + 1) / 2 - n * (n - 1) / 2 = n := by
    rw [show n * (n + 1) = n * (n - 1) + n * 2 by ring, Int.add_mul_ediv_right _ _ two_ne_zero]
    ring
  rw [hc.pullback_zpow_id he, hanti, inv_zpow', ← zpow_add, ← sub_eq_add_neg, hexp]

end CubeLaw

end Group

end LineBundleClass

end AlgebraicGeometry

end TauCeti
