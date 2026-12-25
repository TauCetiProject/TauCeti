/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Span.Basic
public import TauCeti.Algebra.BigOperators.AlternatingSum
public import TauCeti.Algebra.BigOperators.Fin
public import TauCeti.Algebra.Group.Conj
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Finsupp
import Mathlib.Tactic.Group
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The K-complex of a module over an algebra with Hurwitz generators

Let `c` be a conjugacy class of a group `G`, let `A` be an algebra over a commutative ring `k`, and
let `r : c → A` satisfy the **Hurwitz relations** `r g * r h = r (g h g⁻¹) * r g`. For an
`A`-module `M`, the K-complex `K(M)` of Ellenberg, Venkatesh and Westerland has in degree `q` the
`k`-module `k[c^q] ⊗ M` of `M`-valued finitely supported functions on `q`-tuples of members of
`c`, here `(Fin q → c) →₀ M`, and differential

`(g₀, …, g_q) ⊗ m ↦ ∑ᵢ (-1)ⁱ (g₀, …, ĝᵢ, …, g_q) ⊗ r(gᵢ^(gᵢ₊₁ ⋯ g_q)) m`,

where `g^h = h⁻¹ g h` and the empty product is `1`. Deleting the `i`-th entry is a face map, and the
Hurwitz relations are exactly what makes these faces satisfy the semisimplicial identities, so the
alternating sum squares to zero (`TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero`).

The motivating case is the ring `R = ⨁ₙ H₀(Hurₙ; k)` of components of Hurwitz spaces, with `r g`
the class of the one-term tuple `(g)`: there the homology of `K(M)` in degrees `0` and `1` controls
the stability of a central element of `R` acting on a graded `R`-module `M`. The construction
needs only the Hurwitz relations, so it is made here for any algebra and any module, without
the internal grading.

For the algebra `R` itself, as a left module over itself, the differential acts on the
coefficients by left multiplications, so it commutes with right multiplication and `K(R)` is a
complex of free right `R`-modules. Its balanced tensor product with a left `R`-module `L` is
isomorphic to `K(L)`, naturally in `L`. Expressing `K(L)` through `K(R)` in this way is the
starting point for comparing the homology of `K(L)` with `Tor` over `R`, which is not done here.

## Main declarations

* `TauCeti.KComplex.suffixConj`: the conjugate `gᵢ^(gᵢ₊₁ ⋯ gₙ₋₁)` of an entry of a tuple by the
  product of the later entries.
* `TauCeti.KComplex.partialProd_removeNth_mul_suffixConj`: deleting an entry and appending its
  conjugate `suffixConj` keeps the ordered product.
* `TauCeti.KComplex.IsHurwitzFamily`: the Hurwitz relations for a family `r : c → A`.
* `TauCeti.KComplex.face`: the `i`-th face map `K(M)_(q+1) → K(M)_q`.
* `TauCeti.KComplex.face_comp_face`: the semisimplicial identities, from the Hurwitz relations.
* `TauCeti.KComplex.d`: the differential, the alternating sum of the faces, with its value on a
  basis tuple `TauCeti.KComplex.d_single`, its low-degree cases `TauCeti.KComplex.d_zero_single`
  and `TauCeti.KComplex.d_one_single`, and `TauCeti.KComplex.d_comp_d`.
* `TauCeti.kComplex`: the K-complex, a chain complex of `k`-modules, whose differential is
  `KComplex.d` (`TauCeti.kComplex_d`).
* `TauCeti.kComplex_d_eq_zero`: when every `r g` acts by zero, as on `k` through an augmentation,
  every differential vanishes.
* `TauCeti.kComplexMap`: an `A`-linear map induces a chain map, functorially
  (`TauCeti.kComplexMap_id`, `TauCeti.kComplexMap_comp`) and additively
  (`TauCeti.kComplexMap_add`, `TauCeti.kComplexMap_zero`).
* `TauCeti.kComplexMulRight`: right multiplication of the coefficients of the K-complex of an
  algebra, as a left module over itself, by an element; these chain maps make it a complex of right
  modules (`TauCeti.kComplexMulRight_one`, `TauCeti.kComplexMulRight_mul`,
  `TauCeti.kComplexMulRight_add`), and its differential is right linear
  (`TauCeti.KComplex.d_op_smul`).
* `TauCeti.kComplexTensor`: the balanced tensor product `K(R) ⊗_R L` of the K-complex of an algebra
  `R`, as a complex of right `R`-modules, with a left `R`-module `L`, whose differential is
  `d ⊗ 1` (`TauCeti.KComplex.dTensor`); with the chain maps `TauCeti.kComplexTensorMap` induced by
  `R`-linear maps.
* `TauCeti.kComplexTensorIso`: the isomorphism of complexes `K(R) ⊗_R L ≅ K(L)` sending
  `(w; a) ⊗ m` to `(w; a m)`, natural in `L`
  (`TauCeti.kComplexTensorMap_comp_kComplexTensorIso_hom`).

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), §4.1, (4.1.1), and the
  proof of Proposition 4.13.
-/

public section

open CategoryTheory

namespace TauCeti

namespace KComplex

variable {G : Type*} [Group G] {c : ConjClasses G} {n : ℕ}

/-- The conjugate `gᵢ^s = s⁻¹ gᵢ s` of the entry `gᵢ` of a tuple `w = (g₀, …, gₙ₋₁)` of members of
the conjugacy class `c` by the product `s = gᵢ₊₁ ⋯ gₙ₋₁` of the later entries, written with the
partial products `Pⱼ = g₀ ⋯ gⱼ₋₁` as `s = Pᵢ₊₁⁻¹ Pₙ`. It is again a member of `c`. -/
def suffixConj (w : Fin n → c.carrier) (i : Fin n) : c.carrier :=
  let s := (Fin.partialProd (fun j ↦ (w j : G)) i.succ)⁻¹ *
    Fin.partialProd (fun j ↦ (w j : G)) (Fin.last n)
  ⟨s⁻¹ * w i * s, c.conj_inv_mem_carrier (w i).property s⟩

/-- The value of `suffixConj w i` in `G`. -/
theorem coe_suffixConj (w : Fin n → c.carrier) (i : Fin n) :
    (suffixConj w i : G) =
      ((Fin.partialProd (fun j ↦ (w j : G)) i.succ)⁻¹ *
          Fin.partialProd (fun j ↦ (w j : G)) (Fin.last n))⁻¹ * w i *
        ((Fin.partialProd (fun j ↦ (w j : G)) i.succ)⁻¹ *
          Fin.partialProd (fun j ↦ (w j : G)) (Fin.last n)) :=
  (rfl)

/-- The conjugate of the entry at position `i` in terms of partial products only:
`Pₙ⁻¹ Pᵢ₊₁ Pᵢ⁻¹ Pₙ`. -/
private theorem coe_suffixConj_eq_partialProd (w : Fin n → c.carrier) (i : Fin n) :
    (suffixConj w i : G) =
      (Fin.partialProd (fun j ↦ (w j : G)) (Fin.last n))⁻¹ *
        Fin.partialProd (fun j ↦ (w j : G)) i.succ *
        (Fin.partialProd (fun j ↦ (w j : G)) i.castSucc)⁻¹ *
        Fin.partialProd (fun j ↦ (w j : G)) (Fin.last n) := by
  rw [coe_suffixConj, ← Fin.partialProd_right_inv (fun j ↦ (w j : G)) i]
  group

/-- The last entry of a tuple is conjugated by the empty product, so it is unchanged. -/
@[simp]
theorem suffixConj_last (w : Fin (n + 1) → c.carrier) :
    suffixConj w (Fin.last n) = w (Fin.last n) :=
  Subtype.ext <| by simp [coe_suffixConj]

/-- Deleting an entry at or before position `i` leaves the entries after the following one, and
hence the conjugate at that position, unchanged. -/
private theorem suffixConj_removeNth_castSucc (w : Fin (n + 2) → c.carrier) {i j : Fin (n + 1)}
    (hij : i ≤ j) : suffixConj (i.castSucc.removeNth w) j = suffixConj w j.succ := by
  apply Subtype.ext
  have hlast : i.castSucc ≤ Fin.last (n + 1) := Fin.le_last _
  have hsucc : i.castSucc ≤ j.succ := (Fin.castSucc_lt_succ_iff.2 hij).le
  have hcast : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.2 hij
  rw [coe_suffixConj_eq_partialProd, coe_suffixConj_eq_partialProd, ← Fin.removeNth_comp,
    Fin.partialProd_removeNth_of_ge _ hlast,
    Fin.partialProd_removeNth_of_ge _ hsucc, Fin.partialProd_removeNth_of_ge _ hcast]
  simp only [Fin.succ_last, Fin.succ_castSucc]
  group

/-- Deleting an entry after position `i` conjugates the conjugate at `i` by the conjugate of the
deleted entry. -/
private theorem suffixConj_removeNth_succ (w : Fin (n + 2) → c.carrier) {i j : Fin (n + 1)}
    (hij : i ≤ j) :
    (suffixConj (j.succ.removeNth w) i : G) =
      suffixConj w j.succ * suffixConj w i.castSucc * (suffixConj w j.succ : G)⁻¹ := by
  have hlast : j.succ ≤ Fin.last (n + 1) := Fin.le_last _
  have hsucc : i.succ ≤ j.succ := Fin.succ_le_succ_iff.2 hij
  have hcast : i.castSucc ≤ j.succ := (Fin.castSucc_lt_succ_iff.2 hij).le
  simp only [coe_suffixConj_eq_partialProd]
  rw [← Fin.removeNth_comp, Fin.partialProd_removeNth_of_ge _ hlast,
    Fin.partialProd_removeNth_of_le _ hsucc, Fin.partialProd_removeNth_of_le _ hcast]
  simp only [Fin.succ_last, Fin.succ_castSucc]
  group

/-- Prepending an entry to a tuple does not change the conjugate at a later position. -/
@[simp]
theorem suffixConj_cons_succ (p : c.carrier) (w : Fin n → c.carrier) (i : Fin n) :
    suffixConj (Fin.cons p w : Fin (n + 1) → c.carrier) i.succ = suffixConj w i := by
  apply Subtype.ext
  simp only [coe_suffixConj, ← Fin.succ_last, Fin.partialProd_succ', Fin.cons_zero, Fin.tail_def,
    Fin.cons_succ]
  group

/-- The first entry `p` of `(p, w)` is conjugated by the ordered product `Pₙ` of `w`:
its conjugate is `Pₙ⁻¹ p Pₙ`. -/
theorem coe_suffixConj_cons_zero (p : c.carrier) (w : Fin n → c.carrier) :
    (suffixConj (Fin.cons p w : Fin (n + 1) → c.carrier) 0 : G) =
      (Fin.partialProd (fun j ↦ (w j : G)) (Fin.last n))⁻¹ * p *
        Fin.partialProd (fun j ↦ (w j : G)) (Fin.last n) := by
  simp only [coe_suffixConj, ← Fin.succ_last, Fin.partialProd_succ', Fin.cons_zero, Fin.tail_def,
    Fin.cons_succ, Fin.partialProd_zero]
  group

/-- The ordered product of a tuple is the ordered product of the tuple with its `i`-th entry
deleted, followed by the conjugate of that entry by the product of the later entries. -/
theorem partialProd_removeNth_mul_suffixConj (w : Fin (n + 1) → c.carrier) (i : Fin (n + 1)) :
    Fin.partialProd (fun j ↦ (i.removeNth w j : G)) (Fin.last n) * (suffixConj w i : G) =
      Fin.partialProd (fun j ↦ (w j : G)) (Fin.last (n + 1)) := by
  rw [coe_suffixConj, ← Fin.removeNth_comp, Fin.partialProd_removeNth_of_ge _ (Fin.le_last i),
    Fin.succ_last, ← Fin.partialProd_right_inv (fun j ↦ (w j : G)) i]
  group

variable (k : Type*) {A : Type*} (M : Type*) [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The `i`-th face map `K(M)_(q+1) → K(M)_q` of the K-complex: it deletes the `i`-th entry `gᵢ`
of a tuple and acts on the coefficient by `r(gᵢ^(gᵢ₊₁ ⋯ g_q))`. -/
noncomputable def face (r : c.carrier → A) {q : ℕ} (i : Fin (q + 1)) :
    ((Fin (q + 1) → c.carrier) →₀ M) →ₗ[k] (Fin q → c.carrier) →₀ M :=
  Finsupp.lsum k fun w ↦
    Finsupp.lsingle (i.removeNth w) ∘ₗ DistribSMul.toLinearMap k M (r (suffixConj w i))

variable {k M}

/-- The family `r : c → A` satisfies the **Hurwitz relations** `r g * r h = r (g h g⁻¹) * r g` for
all `g` and `h` in the conjugacy class `c`. -/
def IsHurwitzFamily (r : c.carrier → A) : Prop :=
  ∀ g h : c.carrier, r g * r h = r ⟨g * h * (g : G)⁻¹, c.conj_mem_carrier h.property g⟩ * r g

/-- Unfolds `IsHurwitzFamily` to the Hurwitz relations. -/
theorem isHurwitzFamily_iff {r : c.carrier → A} :
    IsHurwitzFamily r ↔
      ∀ g h : c.carrier, r g * r h = r ⟨g * h * (g : G)⁻¹, c.conj_mem_carrier h.property g⟩ * r g :=
  Iff.rfl

/-- The face map on a basis tuple. -/
@[simp]
theorem face_single (r : c.carrier → A) {q : ℕ} (i : Fin (q + 1)) (w : Fin (q + 1) → c.carrier)
    (m : M) :
    face k M r i (Finsupp.single w m) =
      Finsupp.single (i.removeNth w) (r (suffixConj w i) • m) := by
  simp [face]

/-- The **semisimplicial identities** of the faces of the K-complex: when `r` satisfies the
Hurwitz relations, `∂ᵢ ∘ ∂ⱼ₊₁ = ∂ⱼ ∘ ∂ᵢ` for `i ≤ j`. -/
theorem face_comp_face {r : c.carrier → A} (hr : IsHurwitzFamily r) {q : ℕ} {i j : Fin (q + 1)}
    (hij : i ≤ j) :
    face k M r i ∘ₗ face k M r j.succ = face k M r j ∘ₗ face k M r i.castSucc := by
  refine Finsupp.lhom_ext fun w m ↦ ?_
  simp only [LinearMap.comp_apply, face_single, smul_smul]
  have hconj : suffixConj (i.castSucc.removeNth w) j = suffixConj w j.succ :=
    suffixConj_removeNth_castSucc w hij
  have hrel := isHurwitzFamily_iff.1 hr (suffixConj w j.succ) (suffixConj w i.castSucc)
  rw [show (⟨_, _⟩ : c.carrier) = suffixConj (j.succ.removeNth w) i from
    Subtype.ext (suffixConj_removeNth_succ w hij).symm] at hrel
  rw [hconj, hrel, Fin.removeNth_removeNth_eq_swap, Fin.succAbove_succ_of_le _ _ hij,
    Fin.predAbove_succ_of_le _ _ hij]

variable (k M) in
/-- The differential `K(M)_(q+1) → K(M)_q` of the K-complex, the alternating sum of the faces:
`(g₀, …, g_q) ⊗ m ↦ ∑ᵢ (-1)ⁱ (g₀, …, ĝᵢ, …, g_q) ⊗ r(gᵢ^(gᵢ₊₁ ⋯ g_q)) m`. -/
noncomputable def d (r : c.carrier → A) (q : ℕ) :
    ((Fin (q + 1) → c.carrier) →₀ M) →ₗ[k] (Fin q → c.carrier) →₀ M :=
  ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • face k M r i

/-- The differential on a basis tuple. -/
theorem d_single (r : c.carrier → A) {q : ℕ} (w : Fin (q + 1) → c.carrier) (m : M) :
    d k M r q (Finsupp.single w m) =
      ∑ i : Fin (q + 1),
        (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (i.removeNth w) (r (suffixConj w i) • m) := by
  simp [d]

/-- In degree one the differential is the action: `(g) ⊗ m ↦ r g • m`, the target being
`M`-valued functions on the single empty tuple. -/
theorem d_zero_single (r : c.carrier → A) (w : Fin 1 → c.carrier) (m : M) :
    d k M r 0 (Finsupp.single w m) = Finsupp.single Fin.elim0 (r (w 0) • m) := by
  have h0 : suffixConj w 0 = w 0 := by simpa using suffixConj_last (n := 0) w
  rw [d_single, Fin.sum_univ_one, h0, Subsingleton.elim (Fin.removeNth 0 w) Fin.elim0]
  simp

/-- In degree two, `(g, h) ⊗ m ↦ (h) ⊗ r(h⁻¹ g h) m - (g) ⊗ r h m`. -/
theorem d_one_single (r : c.carrier → A) (g h : c.carrier) (m : M) :
    d k M r 1 (Finsupp.single ![g, h] m) =
      Finsupp.single ![h]
          (r ⟨(h : G)⁻¹ * g * h, c.conj_inv_mem_carrier g.property h⟩ • m) -
        Finsupp.single ![g] (r h • m) := by
  have h0 : suffixConj ![g, h] 0 = ⟨(h : G)⁻¹ * g * h, c.conj_inv_mem_carrier g.property h⟩ :=
    Subtype.ext <| by
      -- `Pᵢ₊₁⁻¹ Pₙ` for `i = 0` is `P₁⁻¹ P₂ = h`; `simp` normalizes the `Fin` indices to numerals.
      have hs : (Fin.partialProd (fun j ↦ (![g, h] j : G)) (Fin.castSucc 1))⁻¹ *
          Fin.partialProd (fun j ↦ (![g, h] j : G)) (Fin.succ 1) = h := by
        rw [Fin.partialProd_right_inv, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      simp only [Fin.castSucc_one, Fin.succ_one_eq_two] at hs
      simp [coe_suffixConj, hs]
  have h1 : suffixConj ![g, h] 1 = h := by
    simpa using suffixConj_last (n := 1) ![g, h]
  have hw0 : Fin.removeNth 0 ![g, h] = ![h] := by ext i; fin_cases i; simp [Fin.removeNth_apply]
  have hw1 : Fin.removeNth 1 ![g, h] = ![g] := by ext i; fin_cases i; simp [Fin.removeNth_apply]
  rw [d_single, Fin.sum_univ_two, h0, h1, hw0, hw1]
  simp [sub_eq_add_neg]

/-- The differential squares to zero when `r` satisfies the Hurwitz relations. -/
theorem d_comp_d {r : c.carrier → A} (hr : IsHurwitzFamily r) (q : ℕ) :
    d k M r q ∘ₗ d k M r (q + 1) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, d]
  rw [LinearMap.sum_apply _ _ x, map_sum]
  simp only [LinearMap.smul_apply, map_zsmul, LinearMap.sum_apply, LinearMap.zero_apply]
  exact sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ face k M r j (face k M r i x))
    fun _ _ hij ↦ LinearMap.congr_fun (face_comp_face hr hij) x

/-- If every `r g` acts by zero on `M`, for instance on `k` through an augmentation `A → k` killing
every `r g`, then the differential vanishes. -/
theorem d_eq_zero {r : c.carrier → A} (h : ∀ (g : c.carrier) (m : M), r g • m = 0) (q : ℕ) :
    d k M r q = 0 :=
  Finsupp.lhom_ext fun w m ↦ by simp [d_single, h]

variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- An `A`-linear map applied to the coefficients commutes with the differential. -/
theorem d_comp_mapRange (r : c.carrier → A) (f : M →ₗ[A] N) (q : ℕ) :
    d k N r q ∘ₗ Finsupp.mapRange.linearMap (f.restrictScalars k) =
      Finsupp.mapRange.linearMap (f.restrictScalars k) ∘ₗ d k M r q :=
  Finsupp.lhom_ext fun w m ↦ by simp [d_single, map_sum, map_zsmul]

/-- The differential of the K-complex of an algebra, regarded as a left module over itself, is
right linear: `d (f · y) = (d f) · y`, right multiplication acting on the coefficients. -/
theorem d_op_smul {R : Type*} [Ring R] [Algebra k R] (r : c.carrier → R) (q : ℕ) (y : R)
    (f : (Fin (q + 1) → c.carrier) →₀ R) :
    d k R r q (MulOpposite.op y • f) = MulOpposite.op y • d k R r q f := by
  have h {n : ℕ} (g : (Fin n → c.carrier) →₀ R) : MulOpposite.op y • g =
      Finsupp.mapRange.linearMap ((LinearMap.toSpanSingleton R R y).restrictScalars k) g :=
    Finsupp.ext fun w ↦ by simp
  rw [h, h]
  exact LinearMap.congr_fun (d_comp_mapRange r (LinearMap.toSpanSingleton R R y) q) f

section Tensor

open BalancedTensorProduct

variable {R : Type*} [Ring R] [Algebra k R] (L : Type*) [AddCommGroup L] [Module k L] [Module R L]

variable (k) in
/-- The differential `d ⊗ 1 : K(R)_(q+1) ⊗_R L → K(R)_q ⊗_R L` of the balanced tensor product of
the K-complex `K(R)`, a complex of right `R`-modules by `TauCeti.KComplex.d_op_smul`, with a left
`R`-module `L`. -/
noncomputable def dTensor (s : c.carrier → R) (q : ℕ) :
    BalancedTensorProduct k R ((Fin (q + 1) → c.carrier) →₀ R) L →ₗ[k]
      BalancedTensorProduct k R ((Fin q → c.carrier) →₀ R) L :=
  map (d k R s q) LinearMap.id (fun a f ↦ d_op_smul s q a f) fun _ _ ↦ rfl

variable {L}

@[simp]
theorem dTensor_tmul (s : c.carrier → R) {q : ℕ} (f : (Fin (q + 1) → c.carrier) →₀ R) (m : L) :
    dTensor k L s q (tmul k R f m) = tmul k R (d k R s q f) m :=
  map_tmul _ _ _ _ f m

/-- The differential `d ⊗ 1` squares to zero when `s` satisfies the Hurwitz relations. -/
theorem dTensor_comp_dTensor {s : c.carrier → R} (hs : IsHurwitzFamily s) (q : ℕ) :
    dTensor k L s q ∘ₗ dTensor k L s (q + 1) = 0 :=
  hom_ext fun f m ↦ by
    have h := LinearMap.congr_fun (d_comp_d (k := k) (M := R) hs q) f
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
    simp [h]

/-- The differential `d ⊗ 1` commutes with `1 ⊗ f` for an `R`-linear map `f`. -/
theorem dTensor_comp_lTensor {N : Type*} [AddCommGroup N] [Module k N] [Module R N]
    [IsScalarTower k R L] [IsScalarTower k R N] (s : c.carrier → R) (f : L →ₗ[R] N) (q : ℕ) :
    dTensor k N s q ∘ₗ lTensor k _ f = lTensor k _ f ∘ₗ dTensor k L s q :=
  hom_ext fun _ _ ↦ by simp

/-- Evaluating the balanced tensor product on the free right modules `k[c^q] ⊗ R`
(`TauCeti.BalancedTensorProduct.finsuppScalarLeft`) carries the differential `d ⊗ 1` of
`K(R) ⊗_R L` to the differential of `K(L)`. -/
theorem finsuppScalarLeft_comp_dTensor [IsScalarTower k R L] (s : c.carrier → R) (q : ℕ) :
    (finsuppScalarLeft k R (Fin q → c.carrier) L).toLinearMap ∘ₗ dTensor k L s q =
      d k L s q ∘ₗ (finsuppScalarLeft k R (Fin (q + 1) → c.carrier) L).toLinearMap := by
  -- On `g ⊗ m` the evaluation applies the `R`-linear map `(· • m)` to the coefficients of `g`,
  -- and such maps commute with the differential.
  have he {n : ℕ} (g : (Fin n → c.carrier) →₀ R) (m : L) :
      finsuppScalarLeft k R (Fin n → c.carrier) L (tmul k R g m) =
        Finsupp.mapRange.linearMap ((LinearMap.toSpanSingleton R L m).restrictScalars k) g :=
    Finsupp.ext fun w ↦ by rw [finsuppScalarLeft_tmul_apply]; simp
  refine hom_ext fun g m ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, dTensor_tmul, he]
  exact (LinearMap.congr_fun (d_comp_mapRange s (LinearMap.toSpanSingleton R L m) q) g).symm

end Tensor

end KComplex

open KComplex

universe v

variable (k : Type*) {G : Type*} [Group G] {c : ConjClasses G} {A : Type*} [CommRing k]
  [Semiring A] [Algebra k A] (r : c.carrier → A) (hr : IsHurwitzFamily r)
  (M : Type v) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The **K-complex** `K(M)` of a module `M` over an algebra `A` with a family `r : c → A`
satisfying the Hurwitz relations: the chain complex of `k`-modules with `(Fin q → c) →₀ M` in degree
`q` and differential `KComplex.d`, the alternating sum of the faces `KComplex.face`,
`(g₀, …, g_q) ⊗ m ↦ ∑ᵢ (-1)ⁱ (g₀, …, ĝᵢ, …, g_q) ⊗ r(gᵢ^(gᵢ₊₁ ⋯ g_q)) m`. -/
-- Exposed so that its terms unfold to the modules `(Fin q → c) →₀ M` on which `KComplex.d` and
-- the induced chain maps are defined.
@[expose] noncomputable def kComplex : ChainComplex (ModuleCat k) ℕ :=
  ChainComplex.of (fun q ↦ ModuleCat.of k ((Fin q → c.carrier) →₀ M))
    (fun q ↦ ModuleCat.ofHom (d k M r q)) fun q ↦ by
      rw [← ModuleCat.ofHom_comp, d_comp_d hr, ModuleCat.ofHom_zero]

@[simp]
theorem kComplex_X (q : ℕ) :
    (kComplex k r hr M).X q = ModuleCat.of k ((Fin q → c.carrier) →₀ M) :=
  rfl

@[simp]
theorem kComplex_d (q : ℕ) :
    (kComplex k r hr M).d (q + 1) q = ModuleCat.ofHom (d k M r q) :=
  ChainComplex.of_d (fun q ↦ ModuleCat.of k ((Fin q → c.carrier) →₀ M))
    (fun q ↦ ModuleCat.ofHom (d k M r q)) q

variable {k r hr M}

/-- If every `r g` acts by zero on `M`, for instance on `k` through an augmentation `A → k` killing
every `r g`, then every differential of the K-complex vanishes. -/
theorem kComplex_d_eq_zero (h : ∀ (g : c.carrier) (m : M), r g • m = 0) (i j : ℕ) :
    (kComplex k r hr M).d i j = 0 := by
  by_cases hij : i = j + 1
  · subst hij
    rw [kComplex_d, d_eq_zero h]
    exact ModuleCat.ofHom_zero
  · exact (kComplex k r hr M).shape _ _ fun h ↦ hij h.symm

variable {N P : Type v} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]

/-- An `A`-linear map `f : M → N` induces a chain map `K(M) → K(N)`, applying `f` to the
coefficients. -/
noncomputable def kComplexMap (f : M →ₗ[A] N) : kComplex k r hr M ⟶ kComplex k r hr N :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (Finsupp.mapRange.linearMap (f.restrictScalars k)))
    fun q ↦ by
      rw [kComplex_d, kComplex_d]
      exact congrArg ModuleCat.ofHom (d_comp_mapRange r f q)

@[simp]
theorem kComplexMap_f (f : M →ₗ[A] N) (q : ℕ) :
    (kComplexMap (k := k) (r := r) (hr := hr) f).f q =
      ModuleCat.ofHom (Finsupp.mapRange.linearMap (f.restrictScalars k)) :=
  (rfl)

@[simp]
theorem kComplexMap_id : kComplexMap (k := k) (r := r) (hr := hr) (LinearMap.id : M →ₗ[A] M) =
    𝟙 (kComplex k r hr M) := by
  ext q : 1
  simp [LinearMap.restrictScalars_id, Finsupp.mapRange.linearMap_id, ModuleCat.ofHom_id]

@[reassoc, simp]
theorem kComplexMap_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) :
    kComplexMap (k := k) (r := r) (hr := hr) (g ∘ₗ f) =
      kComplexMap (k := k) (r := r) (hr := hr) f ≫ kComplexMap g := by
  ext q : 1
  simp [LinearMap.restrictScalars_comp, Finsupp.mapRange.linearMap_comp, ModuleCat.ofHom_comp]

/-- The chain map induced by a sum of linear maps is the sum of the induced chain maps. -/
@[simp]
theorem kComplexMap_add (f g : M →ₗ[A] N) :
    kComplexMap (k := k) (r := r) (hr := hr) (f + g) =
      kComplexMap (k := k) (r := r) (hr := hr) f + kComplexMap g := by
  ext q : 1
  rw [HomologicalComplex.add_f_apply, kComplexMap_f, kComplexMap_f, kComplexMap_f]
  -- `ModuleCat.ofHom_add` is stated between `ModuleCat.of` objects; the terms of the complex are
  -- these by definition (`kComplex_X`), which `exact` unfolds and `rw` does not.
  exact (congrArg ModuleCat.ofHom (Finsupp.lhom_ext fun w z ↦ by simp)).trans
    (ModuleCat.ofHom_add _ _)

/-- The zero linear map induces the zero chain map. -/
@[simp]
theorem kComplexMap_zero : kComplexMap (k := k) (r := r) (hr := hr) (0 : M →ₗ[A] N) = 0 :=
  left_eq_add.1 (by rw [← kComplexMap_add, add_zero] :
    kComplexMap (k := k) (r := r) (hr := hr) (0 : M →ₗ[A] N) =
      kComplexMap (k := k) (r := r) (hr := hr) 0 + kComplexMap 0)

section MulRight

variable (k) {R : Type*} [Ring R] [Algebra k R] (s : c.carrier → R) (hs : IsHurwitzFamily s)

/-- Right multiplication by `x` on the coefficients of the K-complex `K(R)` of an algebra `R`,
regarded as a left module over itself: the chain map `(w; y) ↦ (w; y x)`. It is a chain map
because the differential acts on the coefficients by left multiplications, and these maps make
`K(R)` a complex of right `R`-modules. -/
noncomputable def kComplexMulRight (x : R) : kComplex k s hs R ⟶ kComplex k s hs R :=
  kComplexMap (LinearMap.toSpanSingleton R R x)

variable {k s hs}

/-- The components of right multiplication by `x` apply right multiplication by `x` to every
coefficient. -/
@[simp]
theorem kComplexMulRight_f (x : R) (q : ℕ) :
    (kComplexMulRight k s hs x).f q =
      ModuleCat.ofHom
        (Finsupp.mapRange.linearMap ((LinearMap.toSpanSingleton R R x).restrictScalars k)) :=
  kComplexMap_f _ q

/-- Right multiplication by `1` is the identity. -/
@[simp]
theorem kComplexMulRight_one : kComplexMulRight k s hs 1 = 𝟙 _ := by
  rw [kComplexMulRight, ← kComplexMap_id]
  congr 1
  ext
  simp

/-- Right multiplication by `x * y` is right multiplication by `x` followed by right
multiplication by `y`: `K(R)` is a complex of right `R`-modules. -/
theorem kComplexMulRight_mul (x y : R) :
    kComplexMulRight k s hs (x * y) = kComplexMulRight k s hs x ≫ kComplexMulRight k s hs y := by
  rw [kComplexMulRight, kComplexMulRight, kComplexMulRight, ← kComplexMap_comp]
  congr 1
  ext
  simp

/-- Right multiplication is additive in the multiplier. -/
@[simp]
theorem kComplexMulRight_add (x y : R) :
    kComplexMulRight k s hs (x + y) = kComplexMulRight k s hs x + kComplexMulRight k s hs y := by
  rw [kComplexMulRight, kComplexMulRight, kComplexMulRight, LinearMap.toSpanSingleton_add,
    kComplexMap_add]

/-- Right multiplication by `0` is zero. -/
@[simp]
theorem kComplexMulRight_zero : kComplexMulRight k s hs 0 = 0 := by
  rw [kComplexMulRight, LinearMap.toSpanSingleton_zero, kComplexMap_zero]

end MulRight

section Tensor

open BalancedTensorProduct

variable {R : Type v} [Ring R] [Algebra k R] (s : c.carrier → R) (hs : IsHurwitzFamily s)
  (L : Type v) [AddCommGroup L] [Module k L] [Module R L]

variable (k) in
/-- The complex `K(R) ⊗_R L` of `k`-modules, for an algebra `R` with a family `s : c → R`
satisfying the Hurwitz relations and a left `R`-module `L`: the K-complex `K(R)` of `R` as a left
module over itself is a complex of right `R`-modules (`TauCeti.KComplex.d_op_smul`), and this is
its balanced tensor product with `L`, with `k[c^q] ⊗ R ⊗_R L` in degree `q` and differential
`d ⊗ 1` (`TauCeti.KComplex.dTensor`). It is isomorphic to the K-complex `K(L)`
(`TauCeti.kComplexTensorIso`). -/
-- Exposed so that its terms unfold to the balanced tensor products on which `KComplex.dTensor`,
-- the comparison with `K(L)` and the induced chain maps are defined.
@[expose] noncomputable def kComplexTensor : ChainComplex (ModuleCat k) ℕ :=
  ChainComplex.of
    (fun q ↦ ModuleCat.of k (BalancedTensorProduct k R ((Fin q → c.carrier) →₀ R) L))
    (fun q ↦ ModuleCat.ofHom (dTensor k L s q)) fun q ↦ by
      rw [← ModuleCat.ofHom_comp, dTensor_comp_dTensor hs, ModuleCat.ofHom_zero]

@[simp]
theorem kComplexTensor_X (q : ℕ) :
    (kComplexTensor k s hs L).X q =
      ModuleCat.of k (BalancedTensorProduct k R ((Fin q → c.carrier) →₀ R) L) :=
  rfl

@[simp]
theorem kComplexTensor_d (q : ℕ) :
    (kComplexTensor k s hs L).d (q + 1) q = ModuleCat.ofHom (dTensor k L s q) :=
  ChainComplex.of_d
    (fun q ↦ ModuleCat.of k (BalancedTensorProduct k R ((Fin q → c.carrier) →₀ R) L))
    (fun q ↦ ModuleCat.ofHom (dTensor k L s q)) q

variable {s hs L} [IsScalarTower k R L]

variable (k s hs L) in
/-- **The tensor comparison** `K(R) ⊗_R L ≅ K(L)`: evaluating the balanced tensor product on the
free right modules `k[c^q] ⊗ R` (`TauCeti.BalancedTensorProduct.finsuppScalarLeft`) is an
isomorphism of complexes, sending `(w; a) ⊗ m` to `(w; a m)`. It is natural in `L`
(`TauCeti.kComplexTensorMap_comp_kComplexTensorIso_hom`); in particular, for a central element `x`
of `R`, such as a central stabilization sum, naturality for the `R`-linear map
`Module.End.smulLeft x` says that it intertwines the actions of `x` through `L`. -/
noncomputable def kComplexTensorIso : kComplexTensor k s hs L ≅ kComplex k s hs L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ (finsuppScalarLeft k R (Fin q → c.carrier) L).toModuleIso) <| by
      rintro _ q rfl
      rw [kComplex_d, kComplexTensor_d, LinearEquiv.toModuleIso_hom, LinearEquiv.toModuleIso_hom]
      -- The terms of both complexes are `ModuleCat.of` modules by definition (`kComplex_X`,
      -- `kComplexTensor_X`), which `exact` unfolds and `rw` does not.
      exact (ModuleCat.ofHom_comp _ _).symm.trans <| (congrArg ModuleCat.ofHom
        (finsuppScalarLeft_comp_dTensor s q).symm).trans (ModuleCat.ofHom_comp _ _)

/-- The components of the tensor comparison are the evaluations
`TauCeti.BalancedTensorProduct.finsuppScalarLeft`. -/
@[simp]
theorem kComplexTensorIso_hom_f (q : ℕ) :
    (kComplexTensorIso k s hs L).hom.f q =
      ModuleCat.ofHom (finsuppScalarLeft k R (Fin q → c.carrier) L).toLinearMap :=
  (rfl)

/-- The components of the inverse of the tensor comparison are the inverse evaluations. -/
@[simp]
theorem kComplexTensorIso_inv_f (q : ℕ) :
    (kComplexTensorIso k s hs L).inv.f q =
      ModuleCat.ofHom (finsuppScalarLeft k R (Fin q → c.carrier) L).symm.toLinearMap :=
  (rfl)

variable {N P : Type v} [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup P] [Module k P] [Module R P] [IsScalarTower k R P]

/-- An `R`-linear map `f : L → N` induces the chain map `K(R) ⊗_R L → K(R) ⊗_R N`, the identity
of `K(R)` tensored with `f`. -/
noncomputable def kComplexTensorMap (f : L →ₗ[R] N) :
    kComplexTensor k s hs L ⟶ kComplexTensor k s hs N :=
  ChainComplex.ofHom (fun q ↦ ModuleCat.ofHom (lTensor k _ f)) fun q ↦ by
    rw [kComplexTensor_d, kComplexTensor_d]
    -- The terms of the complex are `ModuleCat.of` modules by definition (`kComplexTensor_X`),
    -- which `exact` unfolds and `rw` does not.
    exact (ModuleCat.ofHom_comp _ _).symm.trans <|
      (congrArg ModuleCat.ofHom (dTensor_comp_lTensor s f q)).trans (ModuleCat.ofHom_comp _ _)

@[simp]
theorem kComplexTensorMap_f (f : L →ₗ[R] N) (q : ℕ) :
    (kComplexTensorMap (k := k) (s := s) (hs := hs) f).f q = ModuleCat.ofHom (lTensor k _ f) :=
  (rfl)

@[simp]
theorem kComplexTensorMap_id :
    kComplexTensorMap (k := k) (s := s) (hs := hs) (LinearMap.id : L →ₗ[R] L) =
      𝟙 (kComplexTensor k s hs L) := by
  ext q : 1
  rw [kComplexTensorMap_f, lTensor_id, HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

@[reassoc, simp]
theorem kComplexTensorMap_comp (f : L →ₗ[R] N) (g : N →ₗ[R] P) :
    kComplexTensorMap (k := k) (s := s) (hs := hs) (g ∘ₗ f) =
      kComplexTensorMap (k := k) (s := s) (hs := hs) f ≫ kComplexTensorMap g := by
  ext q : 1
  rw [kComplexTensorMap_f, lTensor_comp, HomologicalComplex.comp_f, kComplexTensorMap_f,
    kComplexTensorMap_f]
  exact ModuleCat.ofHom_comp _ _

/-- **Naturality of the tensor comparison**: under `K(R) ⊗_R L ≅ K(L)`, the identity of `K(R)`
tensored with an `R`-linear map `f` is the chain map `K(f)` applying `f` to the coefficients. -/
@[reassoc]
theorem kComplexTensorMap_comp_kComplexTensorIso_hom (f : L →ₗ[R] N) :
    kComplexTensorMap f ≫ (kComplexTensorIso k s hs N).hom =
      (kComplexTensorIso k s hs L).hom ≫ kComplexMap f := by
  ext q : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, kComplexTensorMap_f,
    kComplexTensorIso_hom_f, kComplexTensorIso_hom_f, kComplexMap_f]
  exact (ModuleCat.ofHom_comp _ _).symm.trans <| (congrArg ModuleCat.ofHom
    (LinearMap.ext fun z ↦ finsuppScalarLeft_lTensor k R _ L f z)).trans (ModuleCat.ofHom_comp _ _)

end Tensor

end TauCeti
