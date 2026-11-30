/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
public import Mathlib.GroupTheory.Torsion
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.GroupTheory.Torsion.Basic

/-!
# Primary components of finite bilinear and quadratic modules

The primary components of a finite abelian group are already defined by Mathlib as
`AddCommGroup.primaryComponent`. This file proves the form-theoretic fact needed to decompose
finite bilinear and quadratic modules: components belonging to distinct primes are orthogonal.

For a bilinear module, orthogonality follows because the value of the pairing on a `p`-primary and
a `q`-primary element is annihilated by powers of both `p` and `q`.  Those powers are coprime when
the primes are distinct.  The quadratic statements then follow from the polar identity.  Finite-sum
versions record that both raw forms split as sums of their restrictions whenever the summands lie
in pairwise distinct primary components. Primary components are also functorial: an isometry
restricts to them, and the `p`-primary component of an orthogonal product is the orthogonal product
of the `p`-primary components.

## Main results

* `TauCeti.FiniteBilinearModule.primaryComponent` and
  `TauCeti.FiniteQuadraticModule.primaryComponent`: the `p`-primary component of a finite
  bilinear or quadratic module.
* `TauCeti.FiniteBilinearModule.pairing_eq_zero_of_mem_primaryComponent`: distinct primary
  components are orthogonal elementwise.
* `TauCeti.FiniteBilinearModule.primaryComponent_le_orthogonalComplement_primaryComponent`: the
  corresponding inclusion of additive subgroups.
* `TauCeti.FiniteBilinearModule.isNondegenerate_primaryComponent` and
  `TauCeti.FiniteQuadraticModule.isNondegenerate_primaryComponent`: a nondegenerate pairing
  restricts nondegenerately to each prime-primary component.
* `TauCeti.FiniteBilinearModule.pairing_sum_eq_sum_pairing_of_mem_primaryComponent`: a bilinear
  pairing of primary decompositions is the sum of the component pairings.
* `TauCeti.FiniteQuadraticModule.quadratic_sum_of_mem_primaryComponent`: a quadratic value on a
  sum of primary components is the sum of the component values.
* `TauCeti.FiniteQuadraticModule.odd_natCard_restrict_primaryComponent`: for any odd natural
  number `n`, the restricted `n`-primary component has odd cardinality.
* `TauCeti.FiniteBilinearModule.Isometry.restrictPrimaryComponent` and
  `TauCeti.FiniteQuadraticModule.Isometry.restrictPrimaryComponent`: an isometry restricts to an
  isometry of `p`-primary components, commuting with `.symm`, `refl`, and `trans`.
* `TauCeti.FiniteQuadraticModule.primaryComponentProdIsometry`: the `p`-primary component
  of an orthogonal product is the orthogonal product of the `p`-primary components.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

namespace TauCeti

universe u v

private theorem eq_zero_of_coprime_nsmul_eq_zero {M : Type*} [AddMonoid M] {m n : ℕ} {x : M}
    (hmn : m.Coprime n) (hm : m • x = 0) (hn : n • x = 0) : x = 0 := by
  have horder_m : addOrderOf x ∣ m := by
    rwa [addOrderOf_dvd_iff_nsmul_eq_zero]
  have horder_n : addOrderOf x ∣ n := by
    rwa [addOrderOf_dvd_iff_nsmul_eq_zero]
  rw [← AddMonoid.addOrderOf_eq_one_iff]
  exact Nat.eq_one_of_dvd_coprimes hmn horder_m horder_n

namespace FiniteBilinearModule

variable (A : FiniteBilinearModule)

/-- The `p`-primary component of a finite bilinear module, obtained by restricting the pairing to
`AddCommGroup.primaryComponent A p`. -/
abbrev primaryComponent (p : ℕ) : FiniteBilinearModule :=
  A.restrict (AddCommGroup.primaryComponent A p)

/-! ## Orthogonality -/

/-- Elements in the primary components for two distinct primes pair to zero. -/
theorem pairing_eq_zero_of_mem_primaryComponent {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {x y : A} (hx : x ∈ AddCommGroup.primaryComponent A p)
    (hy : y ∈ AddCommGroup.primaryComponent A q) : A.pairing x y = 0 := by
  rw [AddCommGroup.mem_primaryComponent] at hx hy
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  apply eq_zero_of_coprime_nsmul_eq_zero (Nat.coprime_pow_primes m n hp hq hpq)
  · rw [A.pairing_comm x y, ← map_nsmul (A.pairing y) (p ^ m) x, hm, map_zero]
  · rw [← map_nsmul (A.pairing x) (q ^ n) y, hn, map_zero]

/-- The `p`-primary component is contained in the orthogonal complement of the `q`-primary
component when `p` and `q` are distinct primes. -/
theorem primaryComponent_le_orthogonalComplement_primaryComponent {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    AddCommGroup.primaryComponent A p ≤
      A.orthogonalComplement (AddCommGroup.primaryComponent A q) := by
  intro x hx
  rw [A.mem_orthogonalComplement_iff]
  intro y hy
  exact A.pairing_eq_zero_of_mem_primaryComponent hp hq hpq hx hy

/-! ## Nondegeneracy of the restricted pairing -/

/-- Multiplication by the prime-to-`p` part of the group cardinality sends every element into the
`p`-primary component.

This is the elementary projection onto the primary part needed to detect the radical of the
restricted pairing. It is stated for the underlying group because it is independent of the form. -/
private theorem ordCompl_natCard_nsmul_mem_primaryComponent (p : ℕ) (x : A) :
    ordCompl[p] (Nat.card A) • x ∈ AddCommGroup.primaryComponent A p := by
  rw [AddCommGroup.mem_primaryComponent]
  refine ⟨(Nat.card A).factorization p, ?_⟩
  rw [← mul_nsmul, Nat.mul_comm, Nat.ordProj_mul_ordCompl_eq_self, card_nsmul_eq_zero']

/-- The restriction of a nondegenerate finite bilinear module to any prime-primary component is
nondegenerate. -/
theorem isNondegenerate_primaryComponent (hA : A.IsNondegenerate) {p : ℕ}
    (hp : p.Prime) :
    (A.primaryComponent p).IsNondegenerate := by
  -- For `x` in the radical of the restricted pairing and arbitrary `z`, pairing `x` with
  -- `ordCompl[p] (Nat.card A) • z` shows the prime-to-`p` part of the cardinality annihilates
  -- `A.pairing x z`, while a power of `p` annihilates it because `x` is `p`-primary.  Those two
  -- integers are coprime, so `A.pairing x z = 0` for every `z` and ambient nondegeneracy applies.
  rw [(A.primaryComponent p).isNondegenerate_iff_injective]
  intro x y hxy
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply hA.eq_zero_of_forall_pairing_eq_zero
  intro z
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp (sub_mem x.property y.property)
  have hcard : Nat.card A ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩
  apply eq_zero_of_coprime_nsmul_eq_zero
      ((Nat.coprime_ordCompl hp hcard).pow_left k)
  · have hmap := DFunLike.congr_fun
      (map_nsmul A.pairing (p ^ k) (x.val - y.val)) z
    rw [hk, map_zero] at hmap
    calc
      p ^ k • A.pairing (x.val - y.val) z =
          (p ^ k • A.pairing (x.val - y.val)) z :=
        (AddMonoidHom.nsmul_apply _ _ _).symm
      _ = (0 : CharacterModule A) z := hmap.symm
      _ = 0 := AddMonoidHom.zero_apply z
  · rw [← map_nsmul (A.pairing (x.val - y.val))]
    have hz := ordCompl_natCard_nsmul_mem_primaryComponent A p z
    have heval := DFunLike.congr_fun hxy
      (⟨ordCompl[p] (Nat.card A) • z, hz⟩ : AddCommGroup.primaryComponent A p)
    rw [map_sub]
    exact sub_eq_zero.mpr heval

/-! ## Finite sums -/

/-- Pairing sums of elements from pairwise distinct primary components keeps only the diagonal
component pairings.  This is the raw bilinear identity used by the canonical primary-decomposition
isometry. -/
theorem pairing_sum_eq_sum_pairing_of_mem_primaryComponent {ι : Type*}
    (s : Finset ι) (p : ι → ℕ) (x y : ι → A)
    (hprime : ∀ i ∈ s, (p i).Prime)
    (hdistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i ≠ p j)
    (hx : ∀ i ∈ s, x i ∈ AddCommGroup.primaryComponent A (p i))
    (hy : ∀ i ∈ s, y i ∈ AddCommGroup.primaryComponent A (p i)) :
    A.pairing (∑ i ∈ s, x i) (∑ i ∈ s, y i) =
      ∑ i ∈ s, A.pairing (x i) (y i) := by
  classical
  rw [← A.toBilin_apply, A.toBilin.map_sum₂ s x]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sum (A.toBilin (x i)) y s]
  have hoff : ∀ j ∈ s, j ≠ i → A.toBilin (x i) (y j) = 0 := by
    intro j hj hji
    rw [A.toBilin_apply]
    exact A.pairing_eq_zero_of_mem_primaryComponent (hprime i hi) (hprime j hj)
      (hdistinct i hi j hj hji.symm) (hx i hi) (hy j hj)
  rw [Finset.sum_eq_single i hoff (fun hnot ↦ (hnot hi).elim), A.toBilin_apply]

/-! ## Primary components under isometries -/

variable {A} in
/-- An isometry carries `p`-primary components onto `p`-primary components, so it restricts to an
isometry between them. -/
def Isometry.restrictPrimaryComponent {B : FiniteBilinearModule} (f : Isometry A B) (p : ℕ) :
    Isometry (A.restrict (AddCommGroup.primaryComponent A p))
      (B.restrict (AddCommGroup.primaryComponent B p)) :=
  f.restrict fun x ↦ by
    simp only [AddCommGroup.mem_primaryComponent, ← map_nsmul, EmbeddingLike.map_eq_zero_iff]

variable {A} in
/-- The restriction of an isometry to primary components acts as the isometry. -/
@[simp]
theorem Isometry.restrictHom_restrictPrimaryComponent_apply {B : FiniteBilinearModule}
    (f : Isometry A B) (p : ℕ) (x : A.restrict (AddCommGroup.primaryComponent A p)) :
    B.restrictHom _ (f.restrictPrimaryComponent p x) = f (A.restrictHom _ x) :=
  f.restrictHom_restrict_apply _ x

/-- The restricted bilinear isometry on `n`-primary components acts as `f` on subtypes. -/
@[simp]
theorem Isometry.coe_restrictPrimaryComponent_apply {A : FiniteBilinearModule.{u}}
    {B : FiniteBilinearModule.{v}} (f : Isometry A B) (n : ℕ)
    (x : AddCommGroup.primaryComponent A n) :
    (f.restrictPrimaryComponent n x : B) = f x.val := by
  simpa [B.restrictHom_apply, A.restrictHom_apply] using
    f.restrictHom_restrictPrimaryComponent_apply n x

/-- Restricting a bilinear isometry to `n`-primary components commutes with inversion. -/
@[simp]
theorem Isometry.restrictPrimaryComponent_symm {A : FiniteBilinearModule.{u}}
    {B : FiniteBilinearModule.{v}} (f : Isometry A B) (n : ℕ) :
    (f.restrictPrimaryComponent n).symm = f.symm.restrictPrimaryComponent n := by
  apply DFunLike.ext
  intro x
  refine EquivLike.injective (f.restrictPrimaryComponent n) ?_
  rw [apply_symm_apply]
  apply Subtype.ext
  rw [coe_restrictPrimaryComponent_apply, coe_restrictPrimaryComponent_apply, apply_symm_apply]

/-- Restricting the identity bilinear isometry to the `n`-primary component gives the identity. -/
@[simp]
theorem Isometry.refl_restrictPrimaryComponent (n : ℕ) :
    (Isometry.refl A).restrictPrimaryComponent n =
      Isometry.refl (A.restrict (AddCommGroup.primaryComponent A n)) := by
  ext x
  rw [coe_restrictPrimaryComponent_apply, refl_apply, refl_apply]

/-- Restricting bilinear isometries to `n`-primary components commutes with composition. -/
@[simp]
theorem Isometry.trans_restrictPrimaryComponent {A : FiniteBilinearModule.{u}}
    {B : FiniteBilinearModule.{v}} {C : FiniteBilinearModule}
    (f : Isometry A B) (g : Isometry B C) (n : ℕ) :
    (f.trans g).restrictPrimaryComponent n =
      (f.restrictPrimaryComponent n).trans (g.restrictPrimaryComponent n) := by
  ext x
  rw [coe_restrictPrimaryComponent_apply, trans_apply, trans_apply,
    coe_restrictPrimaryComponent_apply, coe_restrictPrimaryComponent_apply]

end FiniteBilinearModule

namespace FiniteQuadraticModule

section

variable (A : FiniteQuadraticModule)

/-- The `p`-primary component of a finite quadratic module, obtained by restricting the quadratic
map to `AddCommGroup.primaryComponent A p`. -/
abbrev primaryComponent (p : ℕ) : FiniteQuadraticModule :=
  A.restrict (AddCommGroup.primaryComponent A p)

/-- The polar bilinear module of the `p`-primary component is the `p`-primary component of the
polar bilinear module. -/
theorem primaryComponent_toFiniteBilinearModule (p : ℕ) :
    (A.primaryComponent p).toFiniteBilinearModule = A.toFiniteBilinearModule.primaryComponent p :=
  rfl

/-- The polar pairing of a nondegenerate finite quadratic module restricts nondegenerately to each
prime-primary component. -/
theorem isNondegenerate_primaryComponent (hA : A.IsNondegenerate) {p : ℕ}
    (hp : p.Prime) :
    (A.primaryComponent p).IsNondegenerate :=
  A.toFiniteBilinearModule.isNondegenerate_primaryComponent hA hp

/-- For any odd natural number `n`, the restriction of a finite quadratic module to its
`n`-primary component has odd cardinality. -/
theorem odd_natCard_restrict_primaryComponent {n : ℕ} (hn : Odd n) :
    Odd (Nat.card (A.restrict (AddCommGroup.primaryComponent A n))) := by
  rw [A.natCard_restrict]
  exact TauCeti.AddCommGroup.odd_natCard_primaryComponent hn

/-- A quadratic map is additive on elements belonging to primary components for distinct primes. -/
theorem quadratic_add_of_mem_primaryComponent {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {x y : A}
    (hx : x ∈ AddCommGroup.primaryComponent A p)
    (hy : y ∈ AddCommGroup.primaryComponent A q) :
    A.quadratic (x + y) = A.quadratic x + A.quadratic y := by
  rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
    A.toFiniteBilinearModule.pairing_eq_zero_of_mem_primaryComponent hp hq hpq hx hy, add_zero]

/-- The quadratic value of a sum of elements from pairwise distinct primary components is the sum
of their quadratic values.  This is the raw quadratic identity used by the canonical
primary-decomposition isometry. -/
theorem quadratic_sum_of_mem_primaryComponent {ι : Type*}
    (s : Finset ι) (p : ι → ℕ) (x : ι → A)
    (hprime : ∀ i ∈ s, (p i).Prime)
    (hdistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i ≠ p j)
    (hx : ∀ i ∈ s, x i ∈ AddCommGroup.primaryComponent A (p i)) :
    A.quadratic (∑ i ∈ s, x i) = ∑ i ∈ s, A.quadratic (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hiprime : (p i).Prime := hprime i (Finset.mem_insert_self i s)
      have hisum :
          A.toFiniteBilinearModule.pairing (x i) (∑ j ∈ s, x j) = 0 := by
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro j hj
        exact A.toFiniteBilinearModule.pairing_eq_zero_of_mem_primaryComponent hiprime
          (hprime j (Finset.mem_insert_of_mem hj))
          (hdistinct i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
            (Ne.symm (ne_of_mem_of_not_mem hj hi)))
          (hx i (Finset.mem_insert_self i s)) (hx j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert hi, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing, hisum,
        add_zero, Finset.sum_insert hi]
      exact congrArg (A.quadratic (x i) + ·) <| ih
        (fun j hj ↦ hprime j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk hjk ↦ hdistinct j (Finset.mem_insert_of_mem hj) k
          (Finset.mem_insert_of_mem hk) hjk)
        (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))

/-! ## Primary components under isometries and orthogonal products -/

variable {A} in
/-- An isometry carries `p`-primary components onto `p`-primary components, so it restricts to an
isometry between them. -/
def Isometry.restrictPrimaryComponent {B : FiniteQuadraticModule} (f : Isometry A B) (p : ℕ) :
    Isometry (A.primaryComponent p) (B.primaryComponent p) :=
  f.restrict fun _ ↦ f.toLinearEquiv.toAddEquiv.map_mem_primaryComponent_iff

variable {A} in
/-- The restriction of an isometry to primary components acts as the isometry. -/
@[simp]
theorem Isometry.restrictHom_restrictPrimaryComponent_apply {B : FiniteQuadraticModule}
    (f : Isometry A B) (p : ℕ) (x : A.primaryComponent p) :
    B.restrictHom (AddCommGroup.primaryComponent B p) (f.restrictPrimaryComponent p x) =
      f (A.restrictHom (AddCommGroup.primaryComponent A p) x) :=
  f.restrictHom_restrict_apply _ x

variable {A} in
/-- The restricted quadratic isometry on `n`-primary components acts as `f` on subtypes. -/
@[simp]
theorem Isometry.coe_restrictPrimaryComponent_apply {B : FiniteQuadraticModule}
    (f : Isometry A B) (n : ℕ) (x : AddCommGroup.primaryComponent A n) :
    (f.restrictPrimaryComponent n x).val = f x.val :=
  (B.restrictHom_apply _ (f.restrictPrimaryComponent n x)).symm.trans <|
    (f.restrictHom_restrictPrimaryComponent_apply n x).trans <|
      congrArg f (A.restrictHom_apply _ x)

variable {A} in
/-- Forgetting the quadratic map on a primary-component restriction gives the primary-component
restriction of the underlying bilinear isometry. -/
@[simp]
theorem Isometry.restrictPrimaryComponent_toFiniteBilinearModule {B : FiniteQuadraticModule}
    (f : Isometry A B) (p : ℕ) :
    (f.restrictPrimaryComponent p).toFiniteBilinearModule =
      f.toFiniteBilinearModule.restrictPrimaryComponent p := by
  ext x
  apply Subtype.ext
  rw [Isometry.toFiniteBilinearModule_apply]
  exact (B.restrictHom_apply _ ((f.restrictPrimaryComponent p) x)).symm.trans <|
    (Isometry.restrictHom_restrictPrimaryComponent_apply f p x).trans <|
      (congrArg f (A.restrictHom_apply _ x)).trans <|
        (Isometry.toFiniteBilinearModule_apply f x.val).symm.trans
          (FiniteBilinearModule.Isometry.coe_restrictPrimaryComponent_apply
            f.toFiniteBilinearModule p x).symm

variable {A} in
/-- Restricting a quadratic isometry to `n`-primary components commutes with inversion. -/
@[simp]
theorem Isometry.restrictPrimaryComponent_symm {B : FiniteQuadraticModule}
    (f : Isometry A B) (n : ℕ) :
    (f.restrictPrimaryComponent n).symm = Isometry.restrictPrimaryComponent f.symm n := by
  apply DFunLike.ext
  intro x
  refine EquivLike.injective (f.restrictPrimaryComponent n) ?_
  rw [QuadraticMap.IsometryEquiv.apply_symm_apply]
  exact Subtype.ext <|
    (B.restrictHom_apply _ x).symm.trans <|
      (QuadraticMap.IsometryEquiv.apply_symm_apply f (B.restrictHom _ x)).symm.trans <|
        (congrArg f (Isometry.restrictHom_restrictPrimaryComponent_apply f.symm n x)).symm.trans <|
          (Isometry.restrictHom_restrictPrimaryComponent_apply f n _).symm.trans
            (B.restrictHom_apply _ _)

/-- Restricting the identity quadratic isometry to the `n`-primary component gives the identity. -/
@[simp]
theorem Isometry.refl_restrictPrimaryComponent (n : ℕ) :
    Isometry.restrictPrimaryComponent (QuadraticMap.IsometryEquiv.refl A.quadratic) n =
      QuadraticMap.IsometryEquiv.refl
        (A.restrict (AddCommGroup.primaryComponent A n)).quadratic := by
  apply DFunLike.ext
  intro x
  exact Subtype.ext <|
    (A.restrictHom_apply _ _).symm.trans <|
      (Isometry.restrictHom_restrictPrimaryComponent_apply
        (QuadraticMap.IsometryEquiv.refl A.quadratic) n x).trans
        (A.restrictHom_apply _ x)

variable {A} in
/-- Restricting quadratic isometries to `n`-primary components commutes with composition. -/
@[simp]
theorem Isometry.trans_restrictPrimaryComponent {B C : FiniteQuadraticModule}
    (f : Isometry A B) (g : Isometry B C) (n : ℕ) :
    Isometry.restrictPrimaryComponent (f.trans g) n =
      (f.restrictPrimaryComponent n).trans (g.restrictPrimaryComponent n) := by
  apply DFunLike.ext
  intro x
  exact Subtype.ext <|
    (C.restrictHom_apply _ _).symm.trans <|
      (Isometry.restrictHom_restrictPrimaryComponent_apply (f.trans g) n x).trans <|
        (congrArg g (Isometry.restrictHom_restrictPrimaryComponent_apply f n x).symm).trans <|
          (Isometry.restrictHom_restrictPrimaryComponent_apply g n _).symm.trans
            (C.restrictHom_apply _
              ((g.restrictPrimaryComponent n) ((f.restrictPrimaryComponent n) x)))

/-- **The `p`-primary component of an orthogonal product** is the orthogonal product of the
`p`-primary components (`AddCommGroup.primaryComponent_prod`). -/
def primaryComponentProdIsometry (B : FiniteQuadraticModule) (p : ℕ) :
    Isometry ((A.prod B).primaryComponent p)
      ((A.primaryComponent p).prod (B.primaryComponent p)) :=
  ((A.prod B).restrictCongr (AddCommGroup.primaryComponent_prod A B p)).trans
    (A.restrictProdIsometry _ _)

/-- The first component of `primaryComponentProdIsometry` is the first coordinate. -/
@[simp]
theorem restrictHom_primaryComponentProdIsometry_apply_fst (B : FiniteQuadraticModule)
    (p : ℕ) (x : (A.prod B).primaryComponent p) :
    A.restrictHom (AddCommGroup.primaryComponent A p)
        (A.primaryComponentProdIsometry B p x).1 =
      ((A.prod B).restrictHom (AddCommGroup.primaryComponent (A.prod B) p) x).1 := by
  rw [primaryComponentProdIsometry, Isometry.trans_apply,
    restrictHom_restrictProdIsometry_apply_fst, restrictHom_restrictCongr_apply]

/-- The second component of `primaryComponentProdIsometry` is the second coordinate. -/
@[simp]
theorem restrictHom_primaryComponentProdIsometry_apply_snd (B : FiniteQuadraticModule)
    (p : ℕ) (x : (A.prod B).primaryComponent p) :
    B.restrictHom (AddCommGroup.primaryComponent B p)
        (A.primaryComponentProdIsometry B p x).2 =
      ((A.prod B).restrictHom (AddCommGroup.primaryComponent (A.prod B) p) x).2 := by
  rw [primaryComponentProdIsometry, Isometry.trans_apply,
    restrictHom_restrictProdIsometry_apply_snd, restrictHom_restrictCongr_apply]

end

end FiniteQuadraticModule

end TauCeti
