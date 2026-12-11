/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TauCeti.Data.ZMod.NegOnePow

/-!
# The Hom complex of two periodic complexes

Let `K` and `L` be `n`-periodic complexes, that is cochain complexes indexed by `ZMod n`, in a
preadditive category. A *cochain of degree `r : ZMod n`* from `K` to `L` is a family of maps
`K.X p ⟶ L.X q` for all `p q : ZMod n` with `p + r = q`
(`TauCeti.PeriodicComplex.HomComplex.Cochain`). These form an abelian group, and a module when
the category is linear.

When `n` is even, the sign `(-1)^r` is well defined on `ZMod n` (`ZMod.negOnePow`), and the
differential `δ(f) = d_L ∘ f - (-1)^r f ∘ d_K` of a cochain `f` of degree `r`
(`TauCeti.PeriodicComplex.HomComplex.δ`) squares to zero
(`TauCeti.PeriodicComplex.HomComplex.δ_δ`). The cochains therefore form an `n`-periodic complex
of abelian groups, the Hom complex `TauCeti.PeriodicComplex.homComplex K L`. Its degree-zero
cocycles are the morphisms of periodic complexes
(`TauCeti.PeriodicComplex.HomComplex.homAddEquivCocycle`), and a morphism is a degree-zero
coboundary exactly when it is null-homotopic
(`TauCeti.PeriodicComplex.HomComplex.ofHom_mem_coboundary_iff`): degree-zero cocycles modulo
coboundaries are morphisms modulo null-homotopic morphisms.

For odd `n` there is no sign function on `ZMod n` which alternates along `p ↦ p + 1`
(`ZMod.apply_intCast_eq_negOnePow` at the class of `n`), and only closed degree-zero maps and
homotopies make sense; this file imposes `2 ∣ n` exactly where the sign enters.

The construction follows Joël Riou's Hom complex of cochain complexes indexed by `ℤ`,
`CochainComplex.HomComplex` in `Mathlib.Algebra.Homology.HomotopyCategory.HomComplex`, with the
same sign conventions and the same encoding of cochains by triplets `⟨p, q, hpq⟩`.

## Main definitions

* `TauCeti.PeriodicComplex.HomComplex.Cochain`: cochains of degree `r : ZMod n`.
* `TauCeti.PeriodicComplex.HomComplex.Cochain.ofHom`,
  `TauCeti.PeriodicComplex.HomComplex.Cochain.ofHomotopy`: the cochains of degree `0` and `-1`
  attached to a morphism and to a homotopy.
* `TauCeti.PeriodicComplex.HomComplex.δ`: the differential, for `n` even.
* `TauCeti.PeriodicComplex.homComplex`: the Hom complex, an `n`-periodic complex of abelian
  groups.
* `TauCeti.PeriodicComplex.HomComplex.cocycle`, `TauCeti.PeriodicComplex.HomComplex.coboundary`:
  the cocycles and coboundaries of degree `r`.

## Main results

* `TauCeti.PeriodicComplex.HomComplex.δ_δ`: the differential squares to zero.
* `TauCeti.PeriodicComplex.HomComplex.homAddEquivCocycle`: degree-zero cocycles are morphisms.
* `TauCeti.PeriodicComplex.HomComplex.equivHomotopy`: homotopies between two morphisms are the
  cochains of degree `-1` whose differential is their difference.
* `TauCeti.PeriodicComplex.HomComplex.ofHom_mem_coboundary_iff`: degree-zero coboundaries are the
  null-homotopic morphisms.

## References

* Torkil Stai, *The triangulated hull of periodic complexes*, Mathematical Research Letters
  **25** (2018), 199–236, Section 3.
* Brian Conrad, *Grothendieck duality and base change*, Lecture Notes in Mathematics **1750**,
  Springer (2000), introduction, for the sign conventions.
-/

public section

universe v u

open CategoryTheory Category Limits Preadditive

namespace TauCeti.PeriodicComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type*} [Ring R] [Linear R C]
  {n : ℕ} {K L : CochainComplex C (ZMod n)}

namespace HomComplex

-- The encoding of cochains is exposed, as in Mathlib's `CochainComplex.HomComplex`: the abelian
-- group structure and the component lemmas `Cochain.mk_v`, `Cochain.add_v`, … are definitional.
@[expose] public section CochainEncoding

/-- A term of `HomComplex.Triplet r` is a pair `p q : ZMod n` with `p + r = q`. This type makes
the abelian group structure on cochains a `Pi` instance. -/
structure Triplet (r : ZMod n) where
  /-- The source degree. -/
  p : ZMod n
  /-- The target degree. -/
  q : ZMod n
  /-- The two degrees differ by `r`. -/
  hpq : p + r = q

variable (K L) in
/-- A cochain of degree `r : ZMod n` from `K` to `L`: a map `K.X p ⟶ L.X q` for all
`p q : ZMod n` with `p + r = q`. -/
def Cochain (r : ZMod n) : Type v := ∀ T : Triplet r, K.X T.p ⟶ L.X T.q

namespace Cochain

variable {r : ZMod n}

variable (K L r) in
-- The `SMul` instance is listed first to avoid a `zsmul` diamond, as in Mathlib's `Cochain`.
deriving instance SMul R, AddCommGroup, Module R for Cochain K L r

/-- Constructs a cochain from its values on all `p q` with `p + r = q`. -/
def mk (v : ∀ (p q : ZMod n) (_ : p + r = q), K.X p ⟶ L.X q) : Cochain K L r :=
  fun ⟨p, q, hpq⟩ ↦ v p q hpq

/-- The value of a cochain at `p q` with `p + r = q`. -/
def v (z : Cochain K L r) (p q : ZMod n) (hpq : p + r = q) : K.X p ⟶ L.X q :=
  z ⟨p, q, hpq⟩

end Cochain

end CochainEncoding

namespace Cochain

variable {r : ZMod n}

@[simp]
theorem mk_v (v : ∀ (p q : ZMod n) (_ : p + r = q), K.X p ⟶ L.X q) (p q : ZMod n)
    (hpq : p + r = q) : (Cochain.mk v).v p q hpq = v p q hpq :=
  rfl

theorem congr_v {z₁ z₂ : Cochain K L r} (h : z₁ = z₂) (p q : ZMod n) (hpq : p + r = q) :
    z₁.v p q hpq = z₂.v p q hpq := by
  rw [h]

@[ext]
theorem ext {z₁ z₂ : Cochain K L r} (h : ∀ p q hpq, z₁.v p q hpq = z₂.v p q hpq) : z₁ = z₂ := by
  funext ⟨p, q, hpq⟩
  exact h p q hpq

/-- A cochain of degree `0` is determined by its values `K.X p ⟶ L.X p`. -/
@[ext 1100]
theorem ext₀ {z₁ z₂ : Cochain K L 0}
    (h : ∀ p, z₁.v p p (add_zero p) = z₂.v p p (add_zero p)) : z₁ = z₂ := by
  refine ext fun p q hpq ↦ ?_
  obtain rfl : q = p := by rw [← hpq, add_zero]
  exact h _

@[simp]
theorem zero_v (p q : ZMod n) (hpq : p + r = q) : (0 : Cochain K L r).v p q hpq = 0 :=
  rfl

@[simp]
theorem add_v (z₁ z₂ : Cochain K L r) (p q : ZMod n) (hpq : p + r = q) :
    (z₁ + z₂).v p q hpq = z₁.v p q hpq + z₂.v p q hpq :=
  rfl

@[simp]
theorem sub_v (z₁ z₂ : Cochain K L r) (p q : ZMod n) (hpq : p + r = q) :
    (z₁ - z₂).v p q hpq = z₁.v p q hpq - z₂.v p q hpq :=
  rfl

@[simp]
theorem neg_v (z : Cochain K L r) (p q : ZMod n) (hpq : p + r = q) :
    (-z).v p q hpq = -z.v p q hpq :=
  rfl

@[simp]
theorem smul_v (k : R) (z : Cochain K L r) (p q : ZMod n) (hpq : p + r = q) :
    (k • z).v p q hpq = k • z.v p q hpq :=
  rfl

@[simp]
theorem units_smul_v (k : Rˣ) (z : Cochain K L r) (p q : ZMod n) (hpq : p + r = q) :
    (k • z).v p q hpq = k • z.v p q hpq :=
  rfl

/-- The cochain of degree `0` given by a family of maps `K.X p ⟶ L.X p`. -/
def ofHoms (ψ : ∀ p, K.X p ⟶ L.X p) : Cochain K L 0 :=
  Cochain.mk fun p q hpq ↦ ψ p ≫ eqToHom (by rw [← hpq, add_zero])

@[simp]
theorem ofHoms_v (ψ : ∀ p, K.X p ⟶ L.X p) (p : ZMod n) :
    (ofHoms ψ).v p p (add_zero p) = ψ p := by
  simp [ofHoms]

/-- The cochain of degree `0` given by a morphism of periodic complexes. -/
def ofHom (φ : K ⟶ L) : Cochain K L 0 :=
  ofHoms fun p ↦ φ.f p

@[simp]
theorem ofHom_v (φ : K ⟶ L) (p : ZMod n) : (ofHom φ).v p p (add_zero p) = φ.f p := by
  simp [ofHom]

@[simp]
theorem ofHom_zero : ofHom (0 : K ⟶ L) = 0 := by
  ext
  simp

@[simp]
theorem ofHom_add (φ₁ φ₂ : K ⟶ L) : ofHom (φ₁ + φ₂) = ofHom φ₁ + ofHom φ₂ := by
  ext
  simp

@[simp]
theorem ofHom_neg (φ : K ⟶ L) : ofHom (-φ) = -ofHom φ := by
  ext
  simp

@[simp]
theorem ofHom_sub (φ₁ φ₂ : K ⟶ L) : ofHom (φ₁ - φ₂) = ofHom φ₁ - ofHom φ₂ := by
  ext
  simp

@[simp]
theorem ofHom_smul (k : R) (φ : K ⟶ L) : ofHom (k • φ) = k • ofHom φ := by
  ext
  simp

theorem ofHom_injective : Function.Injective (ofHom : (K ⟶ L) → Cochain K L 0) :=
  fun φ₁ φ₂ h ↦ by
    ext p
    simpa using congr_v h p p (add_zero p)

/-- The cochain of degree `-1` given by a homotopy between two morphisms. -/
def ofHomotopy {φ₁ φ₂ : K ⟶ L} (ho : Homotopy φ₁ φ₂) : Cochain K L (-1) :=
  Cochain.mk fun p q _ ↦ ho.hom p q

@[simp]
theorem ofHomotopy_v {φ₁ φ₂ : K ⟶ L} (ho : Homotopy φ₁ φ₂) (p q : ZMod n) (hpq : p + -1 = q) :
    (ofHomotopy ho).v p q hpq = ho.hom p q := by
  simp [ofHomotopy]

end Cochain

section Differential

variable [Fact (2 ∣ n)] (r s : ZMod n)

/-- The differential of the Hom complex: for a cochain `z` of degree `r` and `r + 1 = s`,
`δ r s z = d_L ∘ z + (-1)^s z ∘ d_K`, that is `d_L ∘ z - (-1)^r z ∘ d_K`. It is zero unless
`r + 1 = s` (`TauCeti.PeriodicComplex.HomComplex.δ_shape`). -/
def δ (z : Cochain K L r) : Cochain K L s :=
  Cochain.mk fun p q hpq ↦ z.v p (p + r) rfl ≫ L.d (p + r) q +
    s.negOnePow • K.d p (p + s - r) ≫ z.v (p + s - r) q (by rw [sub_add_cancel, hpq])

/-- The components of `δ r s z`, with the intermediate degrees `q - 1` and `p + 1` chosen
freely. -/
theorem δ_v (hrs : r + 1 = s) (z : Cochain K L r) (p q : ZMod n) (hpq : p + s = q)
    (q₁ q₂ : ZMod n) (hq₁ : q₁ = q - 1) (hq₂ : p + 1 = q₂) :
    (δ r s z).v p q hpq =
      z.v p q₁ (by rw [hq₁, ← hpq, ← hrs]; ring) ≫ L.d q₁ q +
        s.negOnePow • K.d p q₂ ≫ z.v q₂ q (by rw [← hq₂, ← hpq, ← hrs]; ring) := by
  obtain rfl : q₁ = p + r := by rw [hq₁, ← hpq, ← hrs]; ring
  obtain rfl : q₂ = p + s - r := by rw [← hq₂, ← hrs]; ring
  rfl

theorem δ_shape (hrs : ¬r + 1 = s) (z : Cochain K L r) : δ r s z = 0 := by
  ext p q hpq
  rw [δ, Cochain.mk_v, Cochain.zero_v, L.shape, K.shape, comp_zero, zero_comp, smul_zero,
    add_zero]
  · exact fun h ↦ hrs (by rw [ComplexShape.up_Rel] at h; linear_combination h)
  · exact fun h ↦ hrs (by rw [ComplexShape.up_Rel] at h; linear_combination h - hpq)

variable (K L R) in
/-- The differential of the Hom complex as a linear map. -/
def δHom : Cochain K L r →ₗ[R] Cochain K L s where
  toFun := δ r s
  map_add' z₁ z₂ := by
    by_cases h : r + 1 = s
    · ext p q hpq
      simp only [δ_v r s h _ p q hpq _ _ rfl rfl, Cochain.add_v, add_comp, comp_add, smul_add]
      abel
    · simp only [δ_shape _ _ h, add_zero]
  map_smul' k z := by
    by_cases h : r + 1 = s
    · ext p q hpq
      simp only [δ_v r s h _ p q hpq _ _ rfl rfl, Cochain.smul_v, Linear.comp_smul,
        Linear.smul_comp, smul_add, smul_comm s.negOnePow k, RingHom.id_apply]
    · simp only [δ_shape _ _ h, smul_zero, RingHom.id_apply]

variable (K L R) in
@[simp]
theorem δHom_apply (z : Cochain K L r) : δHom R K L r s z = δ r s z := by
  simp [δHom]

@[simp]
theorem δ_add (z₁ z₂ : Cochain K L r) : δ r s (z₁ + z₂) = δ r s z₁ + δ r s z₂ :=
  (δHom ℤ K L r s).map_add z₁ z₂

@[simp]
theorem δ_sub (z₁ z₂ : Cochain K L r) : δ r s (z₁ - z₂) = δ r s z₁ - δ r s z₂ :=
  (δHom ℤ K L r s).map_sub z₁ z₂

@[simp]
theorem δ_zero : δ r s (0 : Cochain K L r) = 0 :=
  (δHom ℤ K L r s).map_zero

@[simp]
theorem δ_neg (z : Cochain K L r) : δ r s (-z) = -δ r s z :=
  (δHom ℤ K L r s).map_neg z

@[simp]
theorem δ_smul (k : R) (z : Cochain K L r) : δ r s (k • z) = k • δ r s z :=
  (δHom R K L r s).map_smul k z

/-- **The differential of the Hom complex squares to zero.** -/
@[simp]
theorem δ_δ (r₀ r₁ r₂ : ZMod n) (z : Cochain K L r₀) : δ r₁ r₂ (δ r₀ r₁ z) = 0 := by
  by_cases h₁₂ : r₁ + 1 = r₂
  swap
  · rw [δ_shape _ _ h₁₂]
  by_cases h₀₁ : r₀ + 1 = r₁
  swap
  · rw [δ_shape _ _ h₀₁, δ_zero]
  subst h₀₁ h₁₂
  ext p q hpq
  simp only [δ_v (r₀ + 1) (r₀ + 1 + 1) rfl _ p q hpq _ _ rfl rfl,
    δ_v r₀ (r₀ + 1) rfl z p (q - 1) (by linear_combination hpq) (q - 1 - 1) _ rfl rfl,
    δ_v r₀ (r₀ + 1) rfl z (p + 1) q (by linear_combination hpq) _ (p + 1 + 1) rfl rfl,
    ZMod.negOnePow_add_one, Units.neg_smul, neg_comp, comp_neg, add_comp, comp_add, assoc,
    Linear.units_smul_comp, Linear.comp_units_smul, HomologicalComplex.d_comp_d,
    HomologicalComplex.d_comp_d_assoc, comp_zero, zero_comp, smul_zero, neg_zero, add_zero,
    zero_add, Cochain.zero_v]
  abel

/-- In degree `0`, the differential is the commutator `z ∘ d_K` against `d_L ∘ z`. -/
@[simp]
theorem δ_zero_cochain_v (z : Cochain K L 0) (p q : ZMod n) (hpq : p + 1 = q) :
    (δ 0 1 z).v p q hpq =
      z.v p p (add_zero p) ≫ L.d p q - K.d p q ≫ z.v q q (add_zero q) := by
  rw [δ_v 0 1 (zero_add 1) z p q hpq p q (by rw [← hpq, add_sub_cancel_right]) hpq,
    ZMod.negOnePow_one, Units.neg_smul, one_smul]
  exact (sub_eq_add_neg _ _).symm

/-- The cochain of a morphism is closed. -/
@[simp]
theorem δ_ofHom (φ : K ⟶ L) : δ 0 s (Cochain.ofHom φ) = 0 := by
  by_cases h : (0 : ZMod n) + 1 = s
  · obtain rfl : s = 1 := by rw [← h, zero_add]
    ext p q hpq
    simp [φ.comm]
  · exact δ_shape _ _ h _

/-- The differential of the cochain of a homotopy from `φ₁` to `φ₂` is `φ₁ - φ₂`. -/
@[simp]
theorem δ_ofHomotopy {φ₁ φ₂ : K ⟶ L} (ho : Homotopy φ₁ φ₂) :
    δ (-1) 0 (Cochain.ofHomotopy ho) = Cochain.ofHom φ₁ - Cochain.ofHom φ₂ := by
  ext p
  have eq := ho.comm p
  rw [dNext_eq ho.hom (show (ComplexShape.up (ZMod n)).Rel p (p + 1) from rfl),
    prevD_eq ho.hom (show (ComplexShape.up (ZMod n)).Rel (p - 1) p from sub_add_cancel p 1)]
    at eq
  rw [δ_v (-1) 0 (neg_add_cancel 1) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl]
  simp only [Cochain.ofHomotopy_v, ZMod.negOnePow_zero, one_smul, Cochain.sub_v,
    Cochain.ofHom_v, eq]
  abel

/-- The differential of a cochain of degree `-1` is the null-homotopic morphism it defines. -/
theorem δ_neg_one_cochain (z : Cochain K L (-1)) :
    δ (-1) 0 z = Cochain.ofHom (Homotopy.nullHomotopicMap' fun i j hij ↦
      z.v i j (by rw [ComplexShape.up_Rel] at hij; rw [← hij, add_neg_cancel_right])) := by
  ext p
  rw [δ_v (-1) 0 (neg_add_cancel 1) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl,
    Cochain.ofHom_v, Homotopy.nullHomotopicMap'_f
      (show (ComplexShape.up (ZMod n)).Rel (p - 1) p from sub_add_cancel p 1)
      (show (ComplexShape.up (ZMod n)).Rel p (p + 1) from rfl),
    ZMod.negOnePow_zero, one_smul]
  abel

end Differential

end HomComplex

open HomComplex

variable [Fact (2 ∣ n)]

variable (K L) in
/-- **The Hom complex** of two `n`-periodic complexes, for `n` even: the `n`-periodic complex of
abelian groups with the cochains of degree `r` in degree `r` and differential `δ`. -/
@[expose, simps! X d_hom_apply]
def homComplex : CochainComplex AddCommGrpCat (ZMod n) where
  X r := AddCommGrpCat.of (Cochain K L r)
  d r s := AddCommGrpCat.ofHom (δHom ℤ K L r s).toAddMonoidHom
  shape r s h := by
    ext
    simp [δ_shape _ _ h]
  d_comp_d' _ _ _ _ _ := by
    ext
    simp

namespace HomComplex

variable (K L)

/-- The cocycles of degree `r`: the cochains whose differential vanishes. -/
def cocycle (r : ZMod n) : AddSubgroup (Cochain K L r) :=
  (δHom ℤ K L r (r + 1)).toAddMonoidHom.ker

/-- The coboundaries of degree `r`: the differentials of cochains of degree `r - 1`. -/
def coboundary (r : ZMod n) : AddSubgroup (Cochain K L r) :=
  (δHom ℤ K L (r - 1) r).toAddMonoidHom.range

variable {K L}

theorem mem_cocycle_iff {r s : ZMod n} (hrs : r + 1 = s) (z : Cochain K L r) :
    z ∈ cocycle K L r ↔ δ r s z = 0 := by
  subst hrs
  rfl

theorem mem_coboundary_iff {r s : ZMod n} (hrs : r + 1 = s) (z : Cochain K L s) :
    z ∈ coboundary K L s ↔ ∃ y : Cochain K L r, δ r s y = z := by
  obtain rfl : r = s - 1 := by rw [← hrs, add_sub_cancel_right]
  rfl

variable (K L) in
/-- Every coboundary is a cocycle. -/
theorem coboundary_le_cocycle (r : ZMod n) : coboundary K L r ≤ cocycle K L r := by
  rintro _ ⟨y, rfl⟩
  rw [mem_cocycle_iff rfl]
  exact δ_δ _ _ _ y

@[simp]
theorem ofHom_mem_cocycle (φ : K ⟶ L) : Cochain.ofHom φ ∈ cocycle K L 0 := by
  rw [mem_cocycle_iff (zero_add 1)]
  exact δ_ofHom _ φ

/-- The morphism of periodic complexes given by a cocycle of degree `0`. -/
def homOfCocycle (z : cocycle K L 0) : K ⟶ L where
  f p := (z : Cochain K L 0).v p p (add_zero p)
  comm' p q hpq := by
    have hz := Cochain.congr_v ((mem_cocycle_iff (zero_add 1) _).1 z.property) p q hpq
    rw [δ_zero_cochain_v, Cochain.zero_v, sub_eq_zero] at hz
    exact hz

@[simp]
theorem homOfCocycle_f (z : cocycle K L 0) (p : ZMod n) :
    (homOfCocycle z).f p = (z : Cochain K L 0).v p p (add_zero p) :=
  (rfl)

variable (K L) in
/-- **Degree-zero cocycles are morphisms**: taking the cochain of a morphism identifies the
morphisms of periodic complexes with the cocycles of degree `0` of the Hom complex. -/
def homAddEquivCocycle : (K ⟶ L) ≃+ cocycle K L 0 where
  toFun φ := ⟨Cochain.ofHom φ, ofHom_mem_cocycle φ⟩
  invFun := homOfCocycle
  left_inv φ := by
    ext p
    simp
  right_inv z := by
    ext p
    simp
  map_add' φ₁ φ₂ := by
    ext p
    simp

@[simp]
theorem coe_homAddEquivCocycle_apply (φ : K ⟶ L) :
    (homAddEquivCocycle K L φ : Cochain K L 0) = Cochain.ofHom φ :=
  (rfl)

@[simp]
theorem homAddEquivCocycle_symm_apply (z : cocycle K L 0) :
    (homAddEquivCocycle K L).symm z = homOfCocycle z :=
  (rfl)

variable (K L) in
/-- Homotopies from `φ₁` to `φ₂` are the cochains `z` of degree `-1` with
`φ₁ = δ z + φ₂`. -/
def equivHomotopy (φ₁ φ₂ : K ⟶ L) :
    Homotopy φ₁ φ₂ ≃
      {z : Cochain K L (-1) // Cochain.ofHom φ₁ = δ (-1) 0 z + Cochain.ofHom φ₂} where
  toFun ho := ⟨Cochain.ofHomotopy ho, by rw [δ_ofHomotopy, sub_add_cancel]⟩
  invFun z :=
    { hom i j := if hij : i + -1 = j then z.val.v i j hij else 0
      zero i j hij := dite_eq_right fun h ↦ hij (by rw [ComplexShape.up_Rel, ← h]; ring)
      comm p := by
        have eq := Cochain.congr_v z.property p p (add_zero p)
        have h₁ : (ComplexShape.up (ZMod n)).Rel (p - 1) p := sub_add_cancel p 1
        have h₂ : (ComplexShape.up (ZMod n)).Rel p (p + 1) := rfl
        rw [δ_neg_one_cochain, Cochain.add_v, Cochain.ofHom_v, Cochain.ofHom_v,
          Cochain.ofHom_v, Homotopy.nullHomotopicMap'_f h₁ h₂] at eq
        rw [dNext_eq _ h₂, prevD_eq _ h₁, eq, dite_eq_left (by ring), dite_eq_left (by ring)] }
  left_inv ho := by
    ext i j
    dsimp only
    split_ifs with h
    · rfl
    · exact (ho.zero i j fun h' ↦ h (by rw [ComplexShape.up_Rel] at h'; rw [← h']; ring)).symm
  right_inv z := by
    ext p q hpq
    simp [dite_eq_left hpq]

@[simp]
theorem coe_equivHomotopy_apply {φ₁ φ₂ : K ⟶ L} (ho : Homotopy φ₁ φ₂) :
    (equivHomotopy K L φ₁ φ₂ ho : Cochain K L (-1)) = Cochain.ofHomotopy ho :=
  (rfl)

@[simp]
theorem equivHomotopy_symm_apply_hom {φ₁ φ₂ : K ⟶ L}
    (z : {z : Cochain K L (-1) // Cochain.ofHom φ₁ = δ (-1) 0 z + Cochain.ofHom φ₂})
    (i j : ZMod n) (hij : i + -1 = j) :
    ((equivHomotopy K L φ₁ φ₂).symm z).hom i j = z.val.v i j hij :=
  dite_eq_left hij

/-- **Degree-zero coboundaries are the null-homotopic morphisms.** -/
theorem ofHom_mem_coboundary_iff (φ : K ⟶ L) :
    Cochain.ofHom φ ∈ coboundary K L 0 ↔ Nonempty (Homotopy φ 0) := by
  rw [mem_coboundary_iff (neg_add_cancel 1)]
  have e := equivHomotopy K L φ 0
  rw [Cochain.ofHom_zero] at e
  simp only [add_zero] at e
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm ⟨y, hy.symm⟩⟩, fun ⟨ho⟩ ↦ ⟨_, (e ho).property.symm⟩⟩

end HomComplex

end TauCeti.PeriodicComplex
