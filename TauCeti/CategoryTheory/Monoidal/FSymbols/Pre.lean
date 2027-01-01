/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod

/-!
# Fusion rules and pre-F-symbols

Fusion rules specify the multiplicities of the simple summands of tensor products. Pre-F-symbols
supply invertible changes of fusion basis and the middle-unit triangle, without requiring the
pentagon. Thus an associator can be constructed and its coherence investigated before a monoidal
category is available.

`TauCeti.FusionRules.fuse` records the support of products of sets of labels;
`TauCeti.FusionRules.fuse_assoc_iff` characterizes its associativity by nonzero fusion channels.

`TauCeti.PreFSymbols.PentagonAt` expresses the pentagon at five fixed outer indices, with every
internal channel quantified. `TauCeti.PreFSymbols.pentagonAt_unit_fourth` and
`TauCeti.PreFSymbols.pentagonAt_unit_first` give the pentagons with the unit in the fourth,
respectively first, slot when the F-matrices with the unit in the third, respectively first, slot
are identity matrices. `TauCeti.PreFSymbols.ext` says that the forward matrices determine
all the data, because their two-sided inverses are unique.
`TauCeti.PreFSymbols.F_congr` and `TauCeti.PreFSymbols.Finv_congr` say that entries agree when their
labels are equal and their multiplicity indices have equal values.
`TauCeti.PreFSymbols.sum_F_mul_Finv_row` and `TauCeti.PreFSymbols.sum_F_mul_Finv_column` say that
the products `F[x, y] * F⁻¹[y, x]` add up to `1` in every row and in every column.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.1, eq. (177) and Fig. 17a: fusion-basis conventions and the pentagon equation.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS (2015), §4.9.
-/

public section

namespace TauCeti

universe u v

/-- **Fusion rules** on an index type `ι` of simple objects: a unit index `unit` and the
multiplicity `N a b c = N_{ab}^c` of the simple object `c` in the tensor product of `a` and `b`,
satisfying the unit laws `N_{ua}^b = N_{au}^b = [a = b]`. The unit laws are stated as four fields so
that no decidable equality on `ι` is built in; `TauCeti.FusionRules.N_unit_left` and
`TauCeti.FusionRules.N_unit_right` restate them with `if`. -/
@[ext]
structure FusionRules (ι : Type u) where
  /-- The index of the tensor unit. -/
  unit : ι
  /-- The multiplicity `N_{ab}^c` of `c` in the tensor product of `a` and `b`. -/
  N : ι → ι → ι → ℕ
  /-- The unit is a left unit: `N_{ua}^a = 1`. -/
  N_unit_left_self : ∀ a, N unit a a = 1
  /-- The unit is a left unit: `N_{ua}^b = 0` for `a ≠ b`. -/
  N_unit_left_of_ne : ∀ a b, a ≠ b → N unit a b = 0
  /-- The unit is a right unit: `N_{au}^a = 1`. -/
  N_unit_right_self : ∀ a, N a unit a = 1
  /-- The unit is a right unit: `N_{au}^b = 0` for `a ≠ b`. -/
  N_unit_right_of_ne : ∀ a b, a ≠ b → N a unit b = 0

namespace FusionRules

variable {ι : Type u} (N : FusionRules ι)

attribute [simp] N_unit_left_self N_unit_right_self

/-- The left unit law in the form `N_{ua}^b = [a = b]`. -/
theorem N_unit_left [DecidableEq ι] (a b : ι) : N.N N.unit a b = if a = b then 1 else 0 := by
  split_ifs with h
  · exact h ▸ N.N_unit_left_self a
  · exact N.N_unit_left_of_ne a b h

/-- The right unit law in the form `N_{au}^b = [a = b]`. -/
theorem N_unit_right [DecidableEq ι] (a b : ι) : N.N a N.unit b = if a = b then 1 else 0 := by
  split_ifs with h
  · exact h ▸ N.N_unit_right_self a
  · exact N.N_unit_right_of_ne a b h

/-- The labels occurring with nonzero multiplicity in a product of labels from `A` and `B`. -/
def fuse (A B : Set ι) : Set ι :=
  {c | ∃ a ∈ A, ∃ b ∈ B, N.N a b c ≠ 0}

@[simp]
theorem mem_fuse {A B : Set ι} {c : ι} :
    c ∈ N.fuse A B ↔ ∃ a ∈ A, ∃ b ∈ B, N.N a b c ≠ 0 := Iff.rfl

/-- Fusion support is monotone in both arguments. -/
theorem fuse_mono {A A' B B' : Set ι} (hA : A ⊆ A') (hB : B ⊆ B') :
    N.fuse A B ⊆ N.fuse A' B' := by
  rintro c ⟨a, ha, b, hb, h⟩
  exact ⟨a, hA ha, b, hB hb, h⟩

@[simp]
theorem fuse_empty (A : Set ι) : N.fuse A ∅ = ∅ := by
  ext
  simp

@[simp]
theorem empty_fuse (A : Set ι) : N.fuse ∅ A = ∅ := by
  ext
  simp

@[simp]
theorem fuse_unit (A : Set ι) : N.fuse A {N.unit} = A := by
  classical
  ext c
  simp [N.N_unit_right]

@[simp]
theorem unit_fuse (A : Set ι) : N.fuse {N.unit} A = A := by
  classical
  ext c
  simp [N.N_unit_left]

/-- A fusion channel `u ⊗ a → b` exists only for `a = b`. -/
theorem eq_of_unit_left {a b : ι} (i : Fin (N.N N.unit a b)) : a = b := by
  by_contra h
  exact Fin.elim0 (cast (congrArg Fin (N.N_unit_left_of_ne a b h)) i)

/-- A fusion channel `a ⊗ u → b` exists only for `a = b`. -/
theorem eq_of_unit_right {a b : ι} (i : Fin (N.N a N.unit b)) : a = b := by
  by_contra h
  exact Fin.elim0 (cast (congrArg Fin (N.N_unit_right_of_ne a b h)) i)

/-- Row indices of `F^{abc}_d`: the triples `(e, i, j)` with `i : Fin N_{ab}^e` and
`j : Fin N_{ec}^d`, indexing the left basis `(φ^{ab→e}_i ▷ c) ≫ φ^{ec→d}_j` of
`Hom((a ⊗ b) ⊗ c, d)`. -/
abbrev Left (a b c d : ι) : Type u := Σ e : ι, Fin (N.N a b e) × Fin (N.N e c d)

/-- Column indices of `F^{abc}_d`: the triples `(f, k, l)` with `k : Fin N_{bc}^f` and
`l : Fin N_{af}^d`, indexing the right basis `(a ◁ φ^{bc→f}_k) ≫ φ^{af→d}_l` of
`Hom(a ⊗ (b ⊗ c), d)`. -/
abbrev Right (a b c d : ι) : Type u := Σ f : ι, Fin (N.N b c f) × Fin (N.N a f d)

/-- The unique index of `Hom(u ⊗ a, a)`, whose basis vector is normalized to the left unitor. -/
def unitLeft (a : ι) : Fin (N.N N.unit a a) := ⟨0, by simp⟩

/-- The unique index of `Hom(a ⊗ u, a)`, whose basis vector is normalized to the right unitor. -/
def unitRight (a : ι) : Fin (N.N a N.unit a) := ⟨0, by simp⟩

@[simp]
theorem unitLeft_val (a : ι) : (N.unitLeft a : ℕ) = 0 := (rfl)

@[simp]
theorem unitRight_val (a : ι) : (N.unitRight a : ℕ) = 0 := (rfl)

/-- `TauCeti.FusionRules.unitLeft a` is the only index of `Hom(u ⊗ a, a)`. -/
instance (a : ι) : Unique (Fin (N.N N.unit a a)) where
  default := N.unitLeft a
  uniq i := Fin.ext <| by simpa using i.isLt

/-- `TauCeti.FusionRules.unitRight a` is the only index of `Hom(a ⊗ u, a)`. -/
instance (a : ι) : Unique (Fin (N.N a N.unit a)) where
  default := N.unitRight a
  uniq i := Fin.ext <| by simpa using i.isLt

/-- Fusion support is associative exactly when the two bracketings have the same nonzero
fusion channels for each quadruple of labels. -/
theorem fuse_assoc_iff :
    (∀ A B C, N.fuse (N.fuse A B) C = N.fuse A (N.fuse B C)) ↔
      ∀ a b c d, (∃ e, N.N a b e ≠ 0 ∧ N.N e c d ≠ 0) ↔
        ∃ f, N.N b c f ≠ 0 ∧ N.N a f d ≠ 0 := by
  constructor
  · intro h a b c d
    have hd := Set.ext_iff.mp (h {a} {b} {c}) d
    simpa [fuse] using hd
  · intro h A B C
    ext d
    constructor
    · rintro ⟨e, ⟨a, ha, b, hb, hab⟩, c, hc, hec⟩
      obtain ⟨f, hbc, haf⟩ := (h a b c d).mp ⟨e, hab, hec⟩
      exact ⟨a, ha, f, ⟨b, hb, c, hc, hbc⟩, haf⟩
    · rintro ⟨a, ha, f, ⟨b, hb, c, hc, hbc⟩, haf⟩
      obtain ⟨e, hab, hec⟩ := (h a b c d).mpr ⟨f, hbc, haf⟩
      exact ⟨e, ⟨a, ha, b, hb, hab⟩, c, hc, hec⟩

/-- Associativity of the sums of fusion multiplicities implies associativity of fusion support. -/
theorem fuse_assoc_of_sum_eq [Fintype ι]
    (h : ∀ a b c d, ∑ e, N.N a b e * N.N e c d = ∑ f, N.N b c f * N.N a f d)
    (A B C : Set ι) : N.fuse (N.fuse A B) C = N.fuse A (N.fuse B C) := by
  apply N.fuse_assoc_iff.mpr _ A B C
  intro a b c d
  have hs : ∀ f : ι → ℕ, (∑ e, f e) ≠ 0 ↔ ∃ e, f e ≠ 0 := by
    intro f
    simp
  have heq : (∑ e, N.N a b e * N.N e c d) ≠ 0 ↔
      (∑ f, N.N b c f * N.N a f d) ≠ 0 := by rw [h a b c d]
  simpa only [hs, mul_ne_zero_iff] using heq

end FusionRules

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Invertible F-matrices satisfying the middle-unit triangle, before imposing the pentagon.
The rows and columns use the fusion bases of `(a ⊗ b) ⊗ c` and `a ⊗ (b ⊗ c)`, respectively.
The inverse is determined by the forward matrices (`TauCeti.PreFSymbols.ext`). -/
structure PreFSymbols (R : Type v) [CommSemiring R] (N : FusionRules ι) where
  /-- The F-matrix `F^{abc}_d`, rows `Left`, columns `Right`. -/
  F : ∀ a b c d : ι, Matrix (N.Left a b c d) (N.Right a b c d) R
  /-- The inverse F-matrix `(F^{abc}_d)⁻¹`, rows `Right`, columns `Left`. -/
  Finv : ∀ a b c d : ι, Matrix (N.Right a b c d) (N.Left a b c d) R
  /-- `(F^{abc}_d)⁻¹` is a right inverse of `F^{abc}_d`. -/
  F_mul_Finv : ∀ a b c d, F a b c d * Finv a b c d = 1
  /-- `(F^{abc}_d)⁻¹` is a left inverse of `F^{abc}_d`. -/
  Finv_mul_F : ∀ a b c d, Finv a b c d * F a b c d = 1
  /-- The triangle equation: `F^{auc}_d[(a,0,j),(c,0,l)] = [j = l]`. -/
  triangle : ∀ (a c d : ι) (j l : Fin (N.N a c d)),
    F a N.unit c d ⟨a, N.unitRight a, j⟩ ⟨c, N.unitLeft c, l⟩ = if j = l then 1 else 0

namespace PreFSymbols

variable {R : Type v} [CommSemiring R] {N : FusionRules ι}

/-- Entries of the F-matrices agree when their outer indices are equal and their inner indices have
equal values. -/
theorem F_congr (P : PreFSymbols R N) {a b c d e f a' b' c' d' e' f' : ι}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f')
    {i : Fin (N.N a b e)} {j : Fin (N.N e c d)} {k : Fin (N.N b c f)} {l : Fin (N.N a f d)}
    {i' : Fin (N.N a' b' e')} {j' : Fin (N.N e' c' d')} {k' : Fin (N.N b' c' f')}
    {l' : Fin (N.N a' f' d')} (hi : (i : ℕ) = i') (hj : (j : ℕ) = j') (hk : (k : ℕ) = k')
    (hl : (l : ℕ) = l') :
    P.F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ = P.F a' b' c' d' ⟨e', i', j'⟩ ⟨f', k', l'⟩ := by
  subst ha hb hc hd he hf
  rw [Fin.ext hi, Fin.ext hj, Fin.ext hk, Fin.ext hl]

/-- Entries of the inverse F-matrices agree when their outer indices are equal and their inner
indices have equal values. -/
theorem Finv_congr (P : PreFSymbols R N) {a b c d e f a' b' c' d' e' f' : ι}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f')
    {i : Fin (N.N a b e)} {j : Fin (N.N e c d)} {k : Fin (N.N b c f)} {l : Fin (N.N a f d)}
    {i' : Fin (N.N a' b' e')} {j' : Fin (N.N e' c' d')} {k' : Fin (N.N b' c' f')}
    {l' : Fin (N.N a' f' d')} (hi : (i : ℕ) = i') (hj : (j : ℕ) = j') (hk : (k : ℕ) = k')
    (hl : (l : ℕ) = l') :
    P.Finv a b c d ⟨f, k, l⟩ ⟨e, i, j⟩ = P.Finv a' b' c' d' ⟨f', k', l'⟩ ⟨e', i', j'⟩ := by
  subst ha hb hc hd he hf
  rw [Fin.ext hi, Fin.ext hj, Fin.ext hk, Fin.ext hl]

/-- The pentagon at five fixed outer indices, for all internal fusion channels.
The two sides correspond to `α_{AB,C,D} ≫ α_{A,B,CD}` and
`(α_{A,B,C} ▷ D) ≫ α_{A,BC,D} ≫ (A ◁ α_{B,C,D})`, in the fusion-basis convention. -/
def PentagonAt (P : PreFSymbols R N) (A B C D E : ι) : Prop :=
  ∀ (p q r s : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (i₃ : Fin (N.N q D E)) (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)),
    ∑ l : Fin (N.N p r E),
        P.F p C D E ⟨q, i₂, i₃⟩ ⟨r, k, l⟩ * P.F A B r E ⟨p, i₁, l⟩ ⟨s, m, n⟩ =
      ∑ t : ι, ∑ x : Fin (N.N B C t), ∑ y : Fin (N.N A t q), ∑ z : Fin (N.N t D s),
        P.F A B C q ⟨p, i₁, i₂⟩ ⟨t, x, y⟩ * P.F A t D E ⟨q, y, i₃⟩ ⟨s, z, n⟩ *
          P.F B C D s ⟨t, x, z⟩ ⟨r, k, m⟩

/-- The entrywise equation characterizing the pentagon at fixed outer indices. -/
theorem pentagonAt_iff (P : PreFSymbols R N) (A B C D E : ι) :
    P.PentagonAt A B C D E ↔
      ∀ (p q r s : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
        (i₃ : Fin (N.N q D E)) (k : Fin (N.N C D r)) (m : Fin (N.N B r s))
        (n : Fin (N.N A s E)),
        ∑ l : Fin (N.N p r E),
            P.F p C D E ⟨q, i₂, i₃⟩ ⟨r, k, l⟩ * P.F A B r E ⟨p, i₁, l⟩ ⟨s, m, n⟩ =
          ∑ t : ι, ∑ x : Fin (N.N B C t), ∑ y : Fin (N.N A t q), ∑ z : Fin (N.N t D s),
            P.F A B C q ⟨p, i₁, i₂⟩ ⟨t, x, y⟩ * P.F A t D E ⟨q, y, i₃⟩ ⟨s, z, n⟩ *
              P.F B C D s ⟨t, x, z⟩ ⟨r, k, m⟩ := Iff.rfl

/-- The triangle equation for the inverse F-matrices: `(F^{auc}_d)⁻¹[(c,0,l),(a,0,j)] = [l = j]`.
Every row index of `F^{auc}_d` passes through `a`, and every column index through `c`, so the
triangle equation says that `F^{auc}_d` is an identity matrix; hence so is its inverse. -/
theorem Finv_triangle (P : PreFSymbols R N) (a c d : ι) (l j : Fin (N.N a c d)) :
    P.Finv a N.unit c d ⟨c, N.unitLeft c, l⟩ ⟨a, N.unitRight a, j⟩ = if l = j then 1 else 0 := by
  have h := congrFun (congrFun (P.Finv_mul_F a N.unit c d) ⟨c, N.unitLeft c, l⟩)
    ⟨c, N.unitLeft c, j⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma,
    Fintype.sum_eq_single a fun e he ↦
      Fintype.sum_eq_zero _ fun x ↦ absurd (N.eq_of_unit_right x.1) (Ne.symm he),
    Fintype.sum_prod_type,
    Fintype.sum_eq_single (N.unitRight a) fun i hi ↦ absurd (Subsingleton.elim i _) hi] at h
  simpa [P.triangle, Matrix.one_apply] using h

/-- If the F-matrices with the unit in the third slot are identity matrices, for the canonical
identification of their rows and columns, then the pentagon equations with the unit in the fourth
slot hold. -/
theorem pentagonAt_unit_fourth (P : PreFSymbols R N)
    (h : ∀ (a b d : ι) (i l : Fin (N.N a b d)),
      P.F a b N.unit d ⟨d, i, N.unitRight d⟩ ⟨b, N.unitRight b, l⟩ = if i = l then 1 else 0)
    (A B C E : ι) : P.PentagonAt A B C N.unit E := by
  rw [pentagonAt_iff]
  intro p q r s i₁ i₂ i₃ k m n
  obtain rfl := N.eq_of_unit_right i₃
  obtain rfl := N.eq_of_unit_right k
  rw [Subsingleton.elim i₃ (N.unitRight _), Subsingleton.elim k (N.unitRight _)]
  rw [Fintype.sum_eq_single s fun t ht ↦ Fintype.sum_eq_zero _ fun _ ↦ Fintype.sum_eq_zero _
    fun _ ↦ Fintype.sum_eq_zero _ fun z ↦ absurd (N.eq_of_unit_right z) ht]
  have hd (a : ι) : (default : Fin (N.N a N.unit a)) = N.unitRight a := Subsingleton.elim _ _
  simp [hd, h]

/-- If the F-matrices with the unit in the first slot are identity matrices, for the canonical
identification of their rows and columns, then the pentagon equations with the unit in the first
slot hold. -/
theorem pentagonAt_unit_first (P : PreFSymbols R N)
    (h : ∀ (b c d : ι) (j k : Fin (N.N b c d)),
      P.F N.unit b c d ⟨b, N.unitLeft b, j⟩ ⟨d, k, N.unitLeft d⟩ = if j = k then 1 else 0)
    (B C D E : ι) : P.PentagonAt N.unit B C D E := by
  rw [pentagonAt_iff]
  intro p q r s i₁ i₂ i₃ k m n
  obtain rfl := N.eq_of_unit_left i₁
  obtain rfl := N.eq_of_unit_left n
  rw [Subsingleton.elim i₁ (N.unitLeft _), Subsingleton.elim n (N.unitLeft _)]
  rw [Fintype.sum_eq_single q fun t ht ↦ Fintype.sum_eq_zero _ fun _ ↦ Fintype.sum_eq_zero _
    fun y ↦ absurd (N.eq_of_unit_left y) ht]
  have hd (a : ι) : (default : Fin (N.N N.unit a a)) = N.unitLeft a := Subsingleton.elim _ _
  simp [hd, h]

/-- The inverse F-matrix is the only left inverse of the F-matrix. -/
theorem Finv_eq_of_mul_eq_one (P : PreFSymbols R N) {a b c d : ι}
    {M : Matrix (N.Right a b c d) (N.Left a b c d) R} (h : M * P.F a b c d = 1) :
    P.Finv a b c d = M := by
  rw [← Matrix.one_mul (P.Finv a b c d), ← h, Matrix.mul_assoc, P.F_mul_Finv, Matrix.mul_one]

/-- The products `F[x, y] * F⁻¹[y, x]` in the row `x` add up to `1`. -/
@[simp]
theorem sum_F_mul_Finv_row (P : PreFSymbols R N) {a b c d : ι} (x : N.Left a b c d) :
    ∑ y, P.F a b c d x y * P.Finv a b c d y x = 1 := by
  rw [← Matrix.mul_apply, P.F_mul_Finv, Matrix.one_apply_eq]

/-- The products `F[x, y] * F⁻¹[y, x]` in the column `y` add up to `1`. -/
@[simp]
theorem sum_F_mul_Finv_column (P : PreFSymbols R N) {a b c d : ι} (y : N.Right a b c d) :
    ∑ x, P.F a b c d x y * P.Finv a b c d y x = 1 := by
  simp_rw [mul_comm (P.F a b c d _ y)]
  rw [← Matrix.mul_apply, P.Finv_mul_F, Matrix.one_apply_eq]

/-- Pre-F-symbols are determined by their F-matrices. -/
@[ext]
theorem ext {P Q : PreFSymbols R N} (h : P.F = Q.F) : P = Q := by
  have hinv : Q.Finv = P.Finv := by
    funext a b c d
    exact Q.Finv_eq_of_mul_eq_one (by rw [← h, P.Finv_mul_F])
  cases P
  cases Q
  cases h
  cases hinv
  rfl

end PreFSymbols

end TauCeti
