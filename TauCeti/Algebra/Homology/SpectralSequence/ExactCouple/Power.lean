/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Basic
import TauCeti.CategoryTheory.Subobject.Image

/-!
# The powers of the map `i` of an exact couple

For an exact couple `X` with map `i` of degree `a`, this file defines the composites
`iⁿ : D x ⟶ D (x + n • a)` (`TauCeti.ExactCouple.iPow`) and shows that the object `D y` of the
`n`-th derived couple is the image of `iⁿ` (`TauCeti.ExactCouple.imageSubobject_iPow`), by
induction on `n`. The images of the `iⁿ` ending at a fixed index decrease with `n`, and the kernels
of those starting at a fixed index increase.

The composites `iⁿ` only need an additive monoid of degrees and a category with zero morphisms;
the derived couples need an abelian category graded by an additive group.

As in `TauCeti.ExactCouple`, maps take as argument a proof of the equation between their source and
target indices. The composite `iⁿ⁺¹` is `iⁿ` followed by `i`, through the intermediate index
`x + n • a`.

The couple `X.iterate 0` is `X` with its degree of `j` rewritten (`TauCeti.ExactCouple.ofDegreeEq`),
so its objects `D` and maps `i` and `k` are by definition those of `X`
(`TauCeti.ExactCouple.iterate_zero_D`, `TauCeti.ExactCouple.iterate_zero_i`,
`TauCeti.ExactCouple.iterate_zero_k`). The cases `n = 0` of the inductions rewrite with these
lemmas and with the cases `n = 0` of the definitions; the remaining identities, such as
`X.i h ≫ 𝟙 (X.D y) = 𝟙 (X.D x) ≫ X.i h`, are then checked up to the definitional equality
`(X.iterate 0).D = X.D`.

## Main declarations

* `TauCeti.ExactCouple.iPow`: the composites `iⁿ`.
* `TauCeti.ExactCouple.iterateDι`, `TauCeti.ExactCouple.toIterateD`: the inclusion of the object
  `D y` of the `n`-th derived couple into `D y`, and the corestriction of `iⁿ` to it.
* `TauCeti.ExactCouple.imageSubobject_iPow`: the object `D y` of the `n`-th derived couple is the
  image of `iⁿ`.

## References

* [Stacks, Tag 011T](https://stacks.math.columbia.edu/tag/011T), Lemma 12.21.4.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory Category Limits

universe v u

namespace ExactCouple

variable {C : Type u} [Category.{v} C]

section Power

variable [HasZeroMorphisms C] {κ : Type*} [AddMonoid κ] {a b c : κ} (X : ExactCouple C a b c)

/-- The `n`-fold composite `iⁿ : D x ⟶ D y` of the maps `i` of an exact couple, of degree
`n • a`. -/
def iPow : (n : ℕ) → ⦃x y : κ⦄ → (h : x + n • a = y) → (X.D x ⟶ X.D y)
  | 0, _, _, h => eqToHom (congrArg X.D (by simpa using h))
  | n + 1, x, _, h => iPow n (rfl : x + n • a = _) ≫ X.i (by rw [← h, succ_nsmul, add_assoc])

@[simp]
lemma iPow_zero ⦃x y : κ⦄ (h : x + 0 • a = y) :
    X.iPow 0 h = eqToHom (congrArg X.D (by simpa using h)) :=
  (rfl)

/-- `iⁿ⁺¹` is `iⁿ` followed by `i`. -/
@[reassoc]
lemma iPow_succ (n : ℕ) ⦃x y z : κ⦄ (hxz : x + (n + 1) • a = z) (hxy : x + n • a = y)
    (hyz : y + a = z) : X.iPow (n + 1) hxz = X.iPow n hxy ≫ X.i hyz := by
  subst hxy
  rfl

@[simp]
lemma iPow_one ⦃x y : κ⦄ (h : x + 1 • a = y) : X.iPow 1 h = X.i (by simpa using h) := by
  rw [X.iPow_succ 0 h (y := x) (by simp) (by simpa using h)]
  simp

/-- `iᵐ⁺ⁿ` is `iᵐ` followed by `iⁿ`. -/
@[reassoc]
lemma iPow_add (m n : ℕ) ⦃x y z : κ⦄ (hxz : x + (m + n) • a = z) (hxy : x + m • a = y)
    (hyz : y + n • a = z) : X.iPow (m + n) hxz = X.iPow m hxy ≫ X.iPow n hyz := by
  induction n generalizing z with
  | zero =>
    obtain rfl : y = z := by simpa using hyz
    simp
  | succ n ih =>
    have hz : y + n • a + a = z := by rw [← hyz, succ_nsmul, add_assoc]
    rw [X.iPow_succ n hyz rfl hz,
      ← reassoc_of% ih (by rw [← hxy, add_nsmul, add_assoc]) rfl]
    exact X.iPow_succ (m + n) hxz _ hz

/-- The kernels of the composites `iⁿ` starting at `D x` increase with `n`. -/
lemma kernelSubobject_iPow_mono {m n : ℕ} (hmn : m ≤ n) ⦃x y z : κ⦄
    (hy : x + m • a = y) (hz : x + n • a = z) [HasKernel (X.iPow m hy)]
    [HasKernel (X.iPow n hz)] :
    kernelSubobject (X.iPow m hy) ≤ kernelSubobject (X.iPow n hz) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hyz : y + l • a = z := by rw [← hy, ← hz, add_nsmul, add_assoc]
  have e := X.iPow_add m l hz hy hyz
  have : HasKernel (X.iPow m hy ≫ X.iPow l hyz) := e ▸ ‹HasKernel (X.iPow (m + l) hz)›
  convert kernelSubobject_comp_le (X.iPow m hy) (X.iPow l hyz)

end Power

section Image

variable [HasZeroMorphisms C] {κ : Type*} [AddRightCancelMonoid κ] {a b c : κ}
  (X : ExactCouple C a b c)

/-- The images of the composites `iⁿ` ending at `D y` decrease with `n`. -/
lemma imageSubobject_iPow_anti {m n : ℕ} (hmn : m ≤ n) ⦃w x y : κ⦄ (hw : w + n • a = y)
    (hx : x + m • a = y) [HasImage (X.iPow n hw)] [HasImage (X.iPow m hx)] :
    imageSubobject (X.iPow n hw) ≤ imageSubobject (X.iPow m hx) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  -- `iˡ⁺ᵐ` factors through `D x`, the source of `iᵐ`.
  have hwx : w + l • a = x :=
    add_right_cancel (b := m • a) (by rw [hx, ← hw, add_nsmul, add_assoc])
  have e := X.iPow_add l m hw hwx hx
  have : HasImage (X.iPow l hwx ≫ X.iPow m hx) := e ▸ ‹HasImage (X.iPow (l + m) hw)›
  convert imageSubobject_comp_le (X.iPow l hwx) (X.iPow m hx)

end Image

section Abelian

variable [Abelian C] {κ : Type*} [AddCommGroup κ] {a b c : κ} (X : ExactCouple C a b c)

/-! ### The objects `D` of the iterated derived couples -/

/-- The inclusion into `D y` of the object `D y` of the `n`-th derived couple. -/
def iterateDι : (n : ℕ) → (y : κ) → ((X.iterate n).D y ⟶ X.D y)
  | 0, y => 𝟙 (X.D y)
  | n + 1, y => (X.iterate n).derivedDι y ≫ iterateDι n y

@[simp]
lemma iterateDι_zero (y : κ) : X.iterateDι 0 y = 𝟙 (X.D y) :=
  (rfl)

/-- The inclusion for the `(n + 1)`-st derived couple is that of the derived couple of the `n`-th
one, followed by the inclusion for the `n`-th one. -/
lemma iterateDι_succ (n : ℕ) (y : κ) :
    X.iterateDι (n + 1) y = (X.iterate n).derivedDι y ≫ X.iterateDι n y :=
  (rfl)

instance (n : ℕ) (y : κ) : Mono (X.iterateDι n y) := by
  induction n with
  | zero =>
    rw [iterateDι_zero]
    exact inferInstanceAs (Mono (𝟙 (X.D y)))
  | succ n ih => exact mono_comp ((X.iterate n).derivedDι y) (X.iterateDι n y)

/-- The map `i` of the iterated derived couples is the restriction of `i`. -/
@[reassoc (attr := simp)]
lemma iterate_i_comp_iterateDι (n : ℕ) ⦃x y : κ⦄ (h : x + a = y) :
    (X.iterate n).i h ≫ X.iterateDι n y = X.iterateDι n x ≫ X.i h := by
  induction n with
  | zero =>
    rw [iterate_zero_i, iterateDι_zero, iterateDι_zero]
    exact (comp_id _).trans (id_comp _).symm
  | succ n ih =>
    exact ((X.iterate n).derivedI_ι_assoc h _).trans
      ((congrArg (_ ≫ ·) ih).trans (assoc _ _ _).symm)

/-- The corestriction of `iⁿ : D x ⟶ D y` to the object `D y` of the `n`-th derived couple. -/
def toIterateD : (n : ℕ) → ⦃x y : κ⦄ → (h : x + n • a = y) → (X.D x ⟶ (X.iterate n).D y)
  | 0, _, _, h => eqToHom (congrArg X.D (by simpa using h))
  | n + 1, x, _, h =>
    toIterateD n (rfl : x + n • a = _) ≫
      (X.iterate n).toDerivedD (by rw [← h, succ_nsmul, add_assoc])

@[simp]
lemma toIterateD_zero ⦃x y : κ⦄ (h : x + 0 • a = y) :
    X.toIterateD 0 h = eqToHom (congrArg X.D (by simpa using h)) :=
  (rfl)

/-- The corestriction of `iⁿ⁺¹` is that of `iⁿ` followed by that of the map `i` of the `n`-th
derived couple. -/
lemma toIterateD_succ (n : ℕ) ⦃x y z : κ⦄ (hxz : x + (n + 1) • a = z) (hxy : x + n • a = y)
    (hyz : y + a = z) :
    X.toIterateD (n + 1) hxz = X.toIterateD n hxy ≫ (X.iterate n).toDerivedD hyz := by
  subst hxy
  rfl

instance (n : ℕ) ⦃x y : κ⦄ (h : x + n • a = y) : Epi (X.toIterateD n h) := by
  induction n generalizing y with
  | zero =>
    rw [toIterateD_zero]
    exact inferInstanceAs (Epi (eqToHom (congrArg X.D (by simpa using h))))
  | succ n ih =>
    have hy : x + n • a + a = y := by rw [← h, succ_nsmul, add_assoc]
    rw [X.toIterateD_succ n h rfl hy]
    exact epi_comp (X.toIterateD n rfl) ((X.iterate n).toDerivedD hy)

/-- The object `D y` of the `n`-th derived couple is the image of `iⁿ : D x ⟶ D y`. -/
@[reassoc (attr := simp)]
lemma toIterateD_comp_iterateDι (n : ℕ) ⦃x y : κ⦄ (h : x + n • a = y) :
    X.toIterateD n h ≫ X.iterateDι n y = X.iPow n h := by
  induction n generalizing y with
  | zero =>
    rw [toIterateD_zero, iterateDι_zero, iPow_zero]
    exact comp_id _
  | succ n ih =>
    have hy : x + n • a + a = y := by rw [← h, succ_nsmul, add_assoc]
    rw [X.iPow_succ n h rfl hy, ← ih rfl, assoc, ← iterate_i_comp_iterateDι,
      ← (X.iterate n).toDerivedD_ι_assoc, X.toIterateD_succ n h rfl hy]
    exact assoc _ _ _

/-- The image of `iⁿ : D x ⟶ D y` is the object `D y` of the `n`-th derived couple. -/
lemma imageSubobject_iPow (n : ℕ) ⦃x y : κ⦄ (h : x + n • a = y) :
    imageSubobject (X.iPow n h) = Subobject.mk (X.iterateDι n y) := by
  rw [← X.toIterateD_comp_iterateDι n h, imageSubobject_comp_eq_of_epi, imageSubobject_mono]

end Abelian

section PowerRelations

variable [HasZeroMorphisms C] {κ : Type*} [AddCommMonoid κ] {a b c : κ} (X : ExactCouple C a b c)

/-- The zeroth power of `i` on a single object is the identity. -/
lemma iPow_zero_self ⦃x : κ⦄ (h : x + 0 • a = x) : X.iPow 0 h = 𝟙 (X.D x) := by
  rw [iPow_zero]
  simp

/-- `iⁿ⁺¹` is `i` followed by `iⁿ`. -/
@[reassoc, elementwise]
lemma iPow_succ' (n : ℕ) ⦃w x y : κ⦄ (hwy : w + (n + 1) • a = y) (hwx : w + a = x)
    (hxy : x + n • a = y) : X.iPow (n + 1) hwy = X.i hwx ≫ X.iPow n hxy := by
  have H {m m' : ℕ} (e : m = m') (hm : w + m • a = y) (hm' : w + m' • a = y) :
      X.iPow m hm = X.iPow m' hm' := by
    subst e
    rfl
  have h' : w + (1 + n) • a = y := by rwa [Nat.add_comm 1 n]
  rw [H (Nat.add_comm n 1) hwy h', X.iPow_add 1 n h' (by simpa using hwx) hxy, X.iPow_one]

/-- A positive power of `i` followed by `j` vanishes. -/
@[reassoc (attr := simp), elementwise]
lemma iPow_succ_comp_j (n : ℕ) ⦃w x y : κ⦄ (hwx : w + (n + 1) • a = x) (hxy : x + b = y) :
    X.iPow (n + 1) hwx ≫ X.j hxy = 0 := by
  rw [X.iPow_succ n hwx (rfl : w + n • a = w + n • a) (by rw [← hwx, succ_nsmul, add_assoc]),
    Category.assoc, X.i_comp_j, Limits.comp_zero]

/-- `k` followed by a positive power of `i` vanishes. -/
@[reassoc (attr := simp), elementwise]
lemma k_comp_iPow_succ (n : ℕ) ⦃w x y : κ⦄ (hwx : w + c = x) (hxy : x + (n + 1) • a = y) :
    X.k hwx ≫ X.iPow (n + 1) hxy = 0 := by
  rw [X.iPow_succ' n hxy (rfl : x + a = x + a)
    (by rw [← hxy, add_assoc, add_comm a (n • a), ← succ_nsmul]),
    ← Category.assoc, X.k_comp_i, Limits.zero_comp]

end PowerRelations

section PowerTransport

variable [HasZeroMorphisms C] {κ : Type*} [AddCommGroup κ] {a b c : κ} (X : ExactCouple C a b c)

/-- Changing the degree of `j` along an equality does not change the powers of `i`. -/
lemma ofDegreeEq_iPow {b' : κ} (hb : b = b') (n : ℕ) ⦃x y : κ⦄ (h : x + n • a = y) :
    (X.ofDegreeEq hb).iPow n h = X.iPow n h := by
  subst hb
  induction n generalizing y with
  | zero =>
    obtain rfl : x = y := by simpa using h
    exact ((X.ofDegreeEq rfl).iPow_zero_self h).trans (X.iPow_zero_self h).symm
  | succ n ih =>
    have hx : x + n • a + a = y :=
      (add_assoc x (n • a) a).trans (by rw [← succ_nsmul]; exact h)
    rw [(X.ofDegreeEq rfl).iPow_succ n h (rfl : x + n • a = _) hx,
      X.iPow_succ n h (rfl : x + n • a = _) hx, ih, ofDegreeEq_i]
    -- Both sides reduce to the same composite once the degree of `j` is substituted.
    rfl

end PowerTransport

section DerivedPowers

variable [Abelian C] {κ : Type*} [AddCommGroup κ] {a b c : κ} (X : ExactCouple C a b c)

/-- The powers of `i` on the derived couple are the restrictions of the powers of `i`. -/
@[reassoc, elementwise]
lemma derived_iPow_comp_derivedDι (b' : κ) (hb : b' + a = b) (n : ℕ) ⦃x y : κ⦄
    (h : x + n • a = y) :
    (X.derived b' hb).iPow n h ≫ X.derivedDι y = X.derivedDι x ≫ X.iPow n h := by
  induction n generalizing y with
  | zero =>
    obtain rfl : x = y := by simpa using h
    have left : (X.derived b' hb).iPow 0 h ≫ X.derivedDι x = X.derivedDι x :=
      (congrArg (fun m ↦ m ≫ X.derivedDι x) ((X.derived b' hb).iPow_zero_self h)).trans
        (Category.id_comp _)
    have right : X.derivedDι x ≫ X.iPow 0 h = X.derivedDι x :=
      (congrArg (fun m ↦ X.derivedDι x ≫ m) (X.iPow_zero_self h)).trans (Category.comp_id _)
    exact left.trans right.symm
  | succ n ih =>
    have hx : x + n • a + a = y := by rw [← h, succ_nsmul, add_assoc]
    have hi : (X.derived b' hb).i hx ≫ X.derivedDι y = X.derivedDι (x + n • a) ≫ X.i hx := by
      rw [derived_i]
      exact X.derivedI_ι hx
    rw [(X.derived b' hb).iPow_succ n h (rfl : x + n • a = _) hx,
      X.iPow_succ n h (rfl : x + n • a = _) hx]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun m ↦ (X.derived b' hb).iPow n (rfl : x + n • a = _) ≫ m) hi).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (fun m ↦ m ≫ X.i hx) (ih (rfl : x + n • a = _))).trans
      (Category.assoc _ _ _)

end DerivedPowers


end ExactCouple

end TauCeti
