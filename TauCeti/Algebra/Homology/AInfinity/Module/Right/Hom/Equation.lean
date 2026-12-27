/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Homotopy
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Unsuspended

/-!
# Component equations for right A-infinity module morphisms

A morphism `f : M ⟶ N` of right `A∞` modules is stored as a degree-zero map of suspended bar
comodules commuting with their bar differentials.  This file expands that condition first on a
pure bar word and then in the unsuspended components of `f`, `M`, `N`, and the algebra.

For a cut after `k` of `n` algebra inputs, the target-module term has sign
`(-1) ^ (k * (n - k))`, while the source-module term has sign
`(-1) ^ ((k + 1) * (n - k))`.  The difference records that a morphism component has degree `-k`
and a module operation has degree `1 - k`.  Terms in which an algebra operation collapses a block
carry the same insertion sign as in the module Stasheff equation.

The same expansion applies to a homotopy `h` from `f` to `g`, whose equation
`F - G = b_N H + H b_M` becomes an expression of the difference of the components of `f` and `g`
through the components of `h`, of degree `-k - 1` on `k` algebra inputs.

Conversely, a family of maps of the right degrees satisfying these unsuspended equations is the
family of components of a morphism, or of a homotopy, whose Taylor map evaluates the family on
Koszul-twisted inputs (`TauCeti.AInfinityRightModuleHom.ofComponentEquation`,
`TauCeti.AInfinityRightModuleHom.Homotopy.ofComponentEquation`), as
`TauCeti.AInfinityRightModule.ofStasheff` does for modules.

## Main definitions

* `TauCeti.AInfinityRightModuleHom.ofComponentEquation` and
  `TauCeti.AInfinityRightModuleHom.Homotopy.ofComponentEquation`: a morphism and a homotopy from
  unsuspended components satisfying the unsuspended equations.

## Main results

* `TauCeti.AInfinityRightModuleHom.barMap_tmul_of_tprod`: the bar map expanded over all cuts.
* `TauCeti.AInfinityRightModuleHom.suspendedComponentEquation`: the suspended component equation.
* `TauCeti.AInfinityRightModuleHom.apply_taylor_subword_of_mem`: a Taylor map applied after the
  Taylor map of a morphism on a cut of a homogeneous word, in unsuspended components.
* `TauCeti.AInfinityRightModuleHom.componentEquation`: the full unsuspended component equation on
  homogeneous inputs.
* `TauCeti.AInfinityRightModuleHom.Homotopy.suspendedComponentEquation` and
  `TauCeti.AInfinityRightModuleHom.Homotopy.componentEquation`: the suspended and unsuspended
  component equations of a homotopy.
* `TauCeti.AInfinityRightModuleHom.component_ofComponentEquation` and
  `TauCeti.AInfinityRightModuleHom.Homotopy.component_ofComponentEquation`: the components of the
  constructed morphism and homotopy are the given ones.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Section 4.
* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Sections 1--2.
-/

public section

open scoped BigOperators TensorProduct
open _root_.MultilinearMap (evalNat suspExp)

namespace TauCeti

universe uR uA uM uN

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  {AA : AInfinityAlgebra R A}
  {M : Type uM} {N : Type uN}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

attribute [local instance] Comodule.cofree

namespace AInfinityRightModuleHom

variable {MM : AInfinityRightModule AA M} {NN : AInfinityRightModule AA N}

/-- On a pure word, the bar map of a module morphism applies its Taylor map to every prefix and
retains the corresponding suffix. -/
theorem barMap_tmul_of_tprod (f : AInfinityRightModuleHom MM NN) (n : ℕ) (x : M)
    (a : Fin n → A) :
    f.barMap (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) =
      ∑ k ∈ Finset.range (n + 1),
        f.taylor (x ⊗ₜ[R] TensorWords.subword R a 0 k) ⊗ₜ[R]
          TensorWords.subword R a k (n - k) := by
  rw [barMap_eq_cofreeLift, AInfinityRightModule.cofreeLift_tmul_of_tprod]

/-- The suspended component equation on a word with `n` algebra inputs.  The target Taylor map
after the morphism bar map equals the morphism Taylor map after the source bar differential. -/
theorem suspendedComponentEquation (f : AInfinityRightModuleHom MM NN) (n : ℕ) (x : M)
    (a : Fin n → A) :
    ∑ k ∈ Finset.range (n + 1),
        NN.taylor (f.taylor (x ⊗ₜ[R] TensorWords.subword R a 0 k) ⊗ₜ[R]
          TensorWords.subword R a k (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
          f.taylor (MM.taylor (x ⊗ₜ[R] TensorWords.subword R a 0 k) ⊗ₜ[R]
            TensorWords.subword R a k (n - k)) +
        f.taylor ((MM.grading.shift 1).koszulTwist 1 x ⊗ₜ[R]
          AA.coaugmentedBarDifferential
            (TensorWords.of R A n (PiTensorProduct.tprod R a))) := by
  have h := LinearMap.congr_fun f.taylor_comp_barMap
    (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a))
  rw [LinearMap.comp_apply, barMap_tmul_of_tprod, map_sum, LinearMap.comp_apply,
    AInfinityRightModule.barDifferential_eq,
    AInfinityRightModule.gradedCoderiv_tmul_of_tprod, map_add, map_sum] at h
  exact h

/-- A Taylor map `H` with unsuspended components `h` applied after the Taylor map of `f`, on a cut
after `k` of a homogeneous pure word with `n` algebra inputs: the composite of `h (n - k)` with the
component `f.component k`, with the sign `(-1) ^ (k * (n - k))` of passing the remaining inputs past
a component of degree `-k`, and the global suspension sign. -/
theorem apply_taylor_subword_of_mem {P : Type*} [AddCommGroup P] [Module R P]
    (f : AInfinityRightModuleHom MM NN) {H : (N ⊗[R] TensorWords R A) →ₗ[R] P}
    {h : (n : ℕ) → N →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) P}
    (hHh : ∀ (n : ℕ) (y : N) (a : Fin n → A),
      H (y ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) =
        h n (NN.grading.koszulTwist n y)
          fun i : Fin n ↦ AA.grading.koszulTwist ((n : ℤ) - 1 - i) (a i))
    {n k : ℕ} (hk : k ≤ n) {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e)
    (d : ℕ → ℤ) (a : ℕ → A) (ha : ∀ i < n, a i ∈ AA.grading.piece (d i)) :
    H (f.taylor (x ⊗ₜ[R] TensorWords.subword R (fun i : Fin n ↦ a i) 0 k) ⊗ₜ[R]
        TensorWords.subword R (fun i : Fin n ↦ a i) k (n - k)) =
      negOnePowCast R (n * e + suspExp n d) •
        negOnePowCast R ((k : ℤ) * ((n : ℤ) - k)) •
          evalNat (h (n - k) (evalNat (f.component k x) a)) fun j ↦ a (k + j) := by
  simpa only [add_zero] using
    AInfinityRightModule.apply_comp_subword_of_mem (f := fun r ↦ f.component r) (h := h)
      f.taylor_tmul_of_tprod
      (fun r y p hy b db hb ↦ by
        simpa only [zero_sub, sub_eq_add_neg, zero_add] using f.component_mem_piece r hy b db hb)
      hHh (q := 0) hk hx d a ha

/-- **The unsuspended module-morphism equation** with `n` algebra inputs.  The module input `x`
has degree `e`, and `a 0, …, a (n - 1)` have degrees `d 0, …, d (n - 1)`.

The first sum applies a component of `f` and then an operation of the target module.  The second
applies an operation of the source module and then a component of `f`.  The final sum applies an
algebra operation to a nonempty block before applying a component of `f`. -/
theorem componentEquation (f : AInfinityRightModuleHom MM NN) (n : ℕ)
    {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e) (d : ℕ → ℤ) (a : ℕ → A)
    (ha : ∀ i < n, a i ∈ AA.grading.piece (d i)) :
    ∑ k ∈ Finset.range (n + 1),
        negOnePowCast R ((k : ℤ) * ((n : ℤ) - k)) •
          evalNat (NN.m (n - k + 1) (evalNat (f.component k x) a))
            (fun j ↦ a (k + j)) =
      ∑ k ∈ Finset.range (n + 1),
          negOnePowCast R (((k : ℤ) + 1) * ((n : ℤ) - k)) •
            evalNat (f.component (n - k) (evalNat (MM.m (k + 1) x) a))
              (fun j ↦ a (k + j)) +
        ∑ p ∈ Finset.range n, ∑ s ∈ Finset.Icc 1 (n - p),
          negOnePowCast R ((p : ℤ) + 1 + s * ((n : ℤ) - p - s) +
              (2 - s) * (e + ∑ i ∈ Finset.range p, d i)) •
            evalNat (f.component (p + 1 + (n - p - s)) x)
              (replaceBlock a p s (evalNat (AA.m s) fun j ↦ a (p + j))) := by
  have h := f.suspendedComponentEquation n x (fun i : Fin n ↦ a i)
  rw [Finset.sum_congr rfl fun k hk ↦
      f.apply_taylor_subword_of_mem (h := fun r ↦ NN.m (r + 1)) NN.taylor_tmul_of_tprod
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx d a ha,
    Finset.sum_congr rfl fun k hk ↦
      AInfinityRightModule.apply_comp_subword_of_mem
        (f := fun r ↦ MM.m (r + 1)) (h := fun r ↦ f.component r)
        MM.taylor_tmul_of_tprod
        (fun r y p hy b db hb ↦ MM.m_mem_piece r hy b db hb)
        f.taylor_tmul_of_tprod (q := 1)
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx d a ha] at h
  rw [AInfinityRightModule.apply_coaugmentedBarDifferential_of_tprod f.taylor n
      ((MM.grading.shift 1).koszulTwist 1 x) (fun i : Fin n ↦ a i),
    Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun s hs ↦
      AInfinityRightModule.apply_algebra_splice_of_mem
        (f := fun r ↦ f.component r) f.taylor_tmul_of_tprod
        (by
          have := (Finset.mem_Icc.1 hs).2
          have := Finset.mem_range.1 hp
          omega) hx d a ha] at h
  simp only [← Finset.smul_sum, ← smul_add] at h
  -- Both sides carry the global suspension sign, which is an involution.
  simpa only [add_zero, Nat.succ_eq_add_one, negOnePowCast_smul_negOnePowCast_smul] using
    congrArg (negOnePowCast R (n * e + suspExp n d) • ·) h

/-! ### Both sides of the suspended equations from unsuspended components -/

/-- On a homogeneous pure word, the target Taylor map after the cofree lift of a Taylor map `F`
with unsuspended components `c` of degree `q - n` on `n` algebra inputs: the signed sum, over the
cuts of the word, of target operations after components of `F`. -/
private theorem taylor_cofreeLift_tmul_of_mem {q : ℤ}
    {c : (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N}
    (hc : ∀ (n : ℕ) {x : M} {p : ℤ}, x ∈ MM.grading.piece p → ∀ (a : Fin n → A) (d : Fin n → ℤ),
      (∀ i, a i ∈ AA.grading.piece (d i)) → c n x a ∈ NN.grading.piece (p + ∑ i, d i + (q - n)))
    {F : (M ⊗[R] TensorWords R A) →ₗ[R] N}
    (hFc : ∀ (n : ℕ) (x : M) (a : Fin n → A),
      F (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) =
        c n (MM.grading.koszulTwist n x)
          fun i : Fin n ↦ AA.grading.koszulTwist ((n : ℤ) - 1 - i) (a i))
    (n : ℕ) {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e) (d : ℕ → ℤ) (a : ℕ → A)
    (ha : ∀ i < n, a i ∈ AA.grading.piece (d i)) :
    (NN.taylor ∘ₗ (Comodule.Hom.cofreeLift (C := TensorWords R A) F).toLinearMap)
        (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R fun i : Fin n ↦ a i)) =
      negOnePowCast R (n * e + suspExp n d) •
        ∑ k ∈ Finset.range (n + 1),
          negOnePowCast R (((k : ℤ) + q) * ((n : ℤ) - k)) •
            evalNat (NN.m (n - k + 1) (evalNat (c k x) a)) (fun j ↦ a (k + j)) := by
  rw [LinearMap.comp_apply, AInfinityRightModule.cofreeLift_tmul_of_tprod, map_sum,
    Finset.sum_congr rfl fun k hk ↦
      AInfinityRightModule.apply_comp_subword_of_mem (f := c) (h := fun r ↦ NN.m (r + 1))
        hFc hc NN.taylor_tmul_of_tprod (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx d a ha,
    Finset.smul_sum]

/-- On a homogeneous pure word, a Taylor map `F` with unsuspended components `c` after the source
bar differential: the signed sums of components after source operations and of components after
algebra operations collapsing a block. -/
private theorem apply_barDifferential_tmul_of_mem
    {c : (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N}
    {F : (M ⊗[R] TensorWords R A) →ₗ[R] N}
    (hFc : ∀ (n : ℕ) (x : M) (a : Fin n → A),
      F (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) =
        c n (MM.grading.koszulTwist n x)
          fun i : Fin n ↦ AA.grading.koszulTwist ((n : ℤ) - 1 - i) (a i))
    (n : ℕ) {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e) (d : ℕ → ℤ) (a : ℕ → A)
    (ha : ∀ i < n, a i ∈ AA.grading.piece (d i)) :
    (F ∘ₗ MM.barDifferential)
        (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R fun i : Fin n ↦ a i)) =
      negOnePowCast R (n * e + suspExp n d) •
        (∑ k ∈ Finset.range (n + 1),
            negOnePowCast R (((k : ℤ) + 1) * ((n : ℤ) - k)) •
              evalNat (c (n - k) (evalNat (MM.m (k + 1) x) a)) (fun j ↦ a (k + j)) +
          ∑ p ∈ Finset.range n, ∑ s ∈ Finset.Icc 1 (n - p),
            negOnePowCast R ((p : ℤ) + 1 + s * ((n : ℤ) - p - s) +
                (2 - s) * (e + ∑ i ∈ Finset.range p, d i)) •
              evalNat (c (p + 1 + (n - p - s)) x)
                (replaceBlock a p s (evalNat (AA.m s) fun j ↦ a (p + j)))) := by
  rw [LinearMap.comp_apply, AInfinityRightModule.barDifferential_eq,
    AInfinityRightModule.gradedCoderiv_tmul_of_tprod, map_add, map_sum,
    Finset.sum_congr rfl fun k hk ↦
      AInfinityRightModule.apply_comp_subword_of_mem
        (f := fun r ↦ MM.m (r + 1)) (h := c) MM.taylor_tmul_of_tprod
        (fun r y p hy b db hb ↦ MM.m_mem_piece r hy b db hb) hFc (q := 1)
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx d a ha,
    AInfinityRightModule.apply_coaugmentedBarDifferential_of_tprod F n
      ((MM.grading.shift 1).koszulTwist 1 x) (fun i : Fin n ↦ a i),
    Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun s hs ↦
      AInfinityRightModule.apply_algebra_splice_of_mem (f := c) hFc
        (by
          have := (Finset.mem_Icc.1 hs).2
          have := Finset.mem_range.1 hp
          omega) hx d a ha]
  simp only [← Finset.smul_sum, ← smul_add]

/-! ### Morphisms from their unsuspended components -/

section OfComponentEquation

variable (c : (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N)
  (hc : ∀ (n : ℕ) {x : M} {p : ℤ}, x ∈ MM.grading.piece p → ∀ (a : Fin n → A) (d : Fin n → ℤ),
    (∀ i, a i ∈ AA.grading.piece (d i)) → c n x a ∈ NN.grading.piece (p + ∑ i, d i - n))
  (F : (M ⊗[R] TensorWords R A) →ₗ[R] N)
  (hFc : ∀ (n : ℕ) (x : M) (a : Fin n → A),
    F (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) =
      c n (MM.grading.koszulTwist n x)
        fun i : Fin n ↦ AA.grading.koszulTwist ((n : ℤ) - 1 - i) (a i))
  (hE : ∀ (n : ℕ) {x : M} {e : ℤ}, x ∈ MM.grading.piece e → ∀ (d : ℕ → ℤ) (a : ℕ → A),
    (∀ i < n, a i ∈ AA.grading.piece (d i)) →
    ∑ k ∈ Finset.range (n + 1),
        negOnePowCast R ((k : ℤ) * ((n : ℤ) - k)) •
          evalNat (NN.m (n - k + 1) (evalNat (c k x) a)) (fun j ↦ a (k + j)) =
      ∑ k ∈ Finset.range (n + 1),
          negOnePowCast R (((k : ℤ) + 1) * ((n : ℤ) - k)) •
            evalNat (c (n - k) (evalNat (MM.m (k + 1) x) a)) (fun j ↦ a (k + j)) +
        ∑ p ∈ Finset.range n, ∑ s ∈ Finset.Icc 1 (n - p),
          negOnePowCast R ((p : ℤ) + 1 + s * ((n : ℤ) - p - s) +
              (2 - s) * (e + ∑ i ∈ Finset.range p, d i)) •
            evalNat (c (p + 1 + (n - p - s)) x)
              (replaceBlock a p s (evalNat (AA.m s) fun j ↦ a (p + j))))

include hc in
/-- The degree hypothesis on the components, in the form `p + ∑ i, d i + (0 - n)` used by the
suspension calculations, in which a morphism has `q = 0`. -/
private theorem mem_piece_add_zero_sub (n : ℕ) {x : M} {p : ℤ} (hx : x ∈ MM.grading.piece p)
    (a : Fin n → A) (d : Fin n → ℤ) (ha : ∀ i, a i ∈ AA.grading.piece (d i)) :
    c n x a ∈ NN.grading.piece (p + ∑ i, d i + (0 - n)) := by
  simpa only [zero_sub, ← sub_eq_add_neg] using hc n hx a d ha

include hc hFc hE in
/-- The Taylor map `F` of a family `c` of components of degree `-n` on `n` algebra inputs which
satisfies the unsuspended module-morphism equations intertwines, after its cofree lift, the bar
differentials. -/
private theorem taylor_comp_cofreeLift_eq :
    NN.taylor ∘ₗ (Comodule.Hom.cofreeLift (C := TensorWords R A) F).toLinearMap =
      F ∘ₗ MM.barDifferential := by
  refine AInfinityRightModule.linearMap_ext_of_mem (GM := MM.grading) (GA := AA.grading)
    fun n x e hx d a ha ↦ ?_
  rw [taylor_cofreeLift_tmul_of_mem (mem_piece_add_zero_sub c hc) hFc n hx d a ha,
    apply_barDifferential_tmul_of_mem hFc n hx d a ha]
  simp only [add_zero]
  rw [hE n hx d a ha]

/-- **A morphism of right `A∞` modules from its unsuspended components.** A family `c` of maps
`c n : M ⊗ A^⊗n → N` of cohomological degree `-n` which satisfies the unsuspended module-morphism
equations of `TauCeti.AInfinityRightModuleHom.componentEquation` on homogeneous inputs is the
family of components of a morphism of right `A∞` modules
(`TauCeti.AInfinityRightModuleHom.component_ofComponentEquation`). The Taylor map `F` is supplied
together with its values on pure words, the components on Koszul-twisted inputs. This is the
converse of `TauCeti.AInfinityRightModuleHom.componentEquation`. -/
noncomputable def ofComponentEquation : AInfinityRightModuleHom MM NN :=
  ofTaylor F
    (AInfinityRightModule.isHomogeneous_of_apply_tmul_of_tprod hFc (mem_piece_add_zero_sub c hc))
    (taylor_comp_cofreeLift_eq c hc F hFc hE)

/-- The Taylor map of the morphism built from its components is the given Taylor map. -/
@[simp]
theorem taylor_ofComponentEquation : (ofComponentEquation c hc F hFc hE).taylor = F :=
  taylor_ofTaylor ..

/-- The unsuspended components of the morphism built from components `c` are `c`. -/
@[simp]
theorem component_ofComponentEquation : (ofComponentEquation c hc F hFc hE).component = c := by
  funext n
  ext x a
  have h := (ofComponentEquation c hc F hFc hE).taylor_tmul_of_tprod n (MM.grading.koszulTwist n x)
    fun i ↦ AA.grading.koszulTwist ((n : ℤ) - 1 - i) (a i)
  rw [taylor_ofComponentEquation, hFc] at h
  simpa only [InternalGrading.koszulTwist_koszulTwist] using h.symm

end OfComponentEquation

/-! ### Homotopies -/

namespace Homotopy

variable {f g : AInfinityRightModuleHom MM NN}

/-- On a pure word, the bar map of a module homotopy applies its Taylor map to every prefix and
retains the corresponding suffix. -/
theorem barMap_tmul_of_tprod (h : Homotopy f g) (n : ℕ) (x : M) (a : Fin n → A) :
    h.barMap (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) =
      ∑ k ∈ Finset.range (n + 1),
        h.taylor (x ⊗ₜ[R] TensorWords.subword R a 0 k) ⊗ₜ[R]
          TensorWords.subword R a k (n - k) := by
  rw [barMap_eq_cofreeLift, AInfinityRightModule.cofreeLift_tmul_of_tprod]

/-- The suspended component equation of a module homotopy on a word with `n` algebra inputs: the
difference of the Taylor maps of `f` and `g` is the target Taylor map after the homotopy bar map
plus the homotopy Taylor map after the source bar differential. -/
theorem suspendedComponentEquation (h : Homotopy f g) (n : ℕ) (x : M) (a : Fin n → A) :
    f.taylor (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) -
        g.taylor (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) =
      ∑ k ∈ Finset.range (n + 1),
          NN.taylor (h.taylor (x ⊗ₜ[R] TensorWords.subword R a 0 k) ⊗ₜ[R]
            TensorWords.subword R a k (n - k)) +
        (∑ k ∈ Finset.range (n + 1),
            h.taylor (MM.taylor (x ⊗ₜ[R] TensorWords.subword R a 0 k) ⊗ₜ[R]
              TensorWords.subword R a k (n - k)) +
          h.taylor ((MM.grading.shift 1).koszulTwist 1 x ⊗ₜ[R]
            AA.coaugmentedBarDifferential
              (TensorWords.of R A n (PiTensorProduct.tprod R a)))) := by
  have e := LinearMap.congr_fun h.taylor_sub_taylor
    (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a))
  rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, barMap_tmul_of_tprod,
    map_sum, LinearMap.comp_apply, AInfinityRightModule.barDifferential_eq,
    AInfinityRightModule.gradedCoderiv_tmul_of_tprod, map_add, map_sum] at e
  exact e

/-- **The unsuspended homotopy equation** with `n` algebra inputs.  The module input `x` has
degree `e`, and `a 0, …, a (n - 1)` have degrees `d 0, …, d (n - 1)`.

The difference of the components of `f` and `g` is the sum of three families of terms.  The first
applies a component of the homotopy and then an operation of the target module.  The second
applies an operation of the source module and then a component of the homotopy.  The third
applies an algebra operation to a nonempty block before applying a component of the homotopy.
Its length-zero case is `TauCeti.AInfinityRightModuleHom.Homotopy.linearPart_sub_linearPart`. -/
theorem componentEquation (h : Homotopy f g) (n : ℕ)
    {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e) (d : ℕ → ℤ) (a : ℕ → A)
    (ha : ∀ i < n, a i ∈ AA.grading.piece (d i)) :
    evalNat (f.component n x) a - evalNat (g.component n x) a =
      ∑ k ∈ Finset.range (n + 1),
          negOnePowCast R (((k : ℤ) - 1) * ((n : ℤ) - k)) •
            evalNat (NN.m (n - k + 1) (evalNat (h.component k x) a))
              (fun j ↦ a (k + j)) +
        (∑ k ∈ Finset.range (n + 1),
            negOnePowCast R (((k : ℤ) + 1) * ((n : ℤ) - k)) •
              evalNat (h.component (n - k) (evalNat (MM.m (k + 1) x) a))
                (fun j ↦ a (k + j)) +
          ∑ p ∈ Finset.range n, ∑ s ∈ Finset.Icc 1 (n - p),
            negOnePowCast R ((p : ℤ) + 1 + s * ((n : ℤ) - p - s) +
                (2 - s) * (e + ∑ i ∈ Finset.range p, d i)) •
              evalNat (h.component (p + 1 + (n - p - s)) x)
                (replaceBlock a p s (evalNat (AA.m s) fun j ↦ a (p + j)))) := by
  have hE := h.suspendedComponentEquation n x (fun i : Fin n ↦ a i)
  rw [f.taylor_tmul_of_tprod_of_mem n hx d a ha, g.taylor_tmul_of_tprod_of_mem n hx d a ha,
    Finset.sum_congr rfl fun k hk ↦
      AInfinityRightModule.apply_comp_subword_of_mem
        (f := fun r ↦ h.component r) (h := fun r ↦ NN.m (r + 1))
        h.taylor_tmul_of_tprod
        (fun r y p hy b db hb ↦ by
          simpa only [sub_eq_add_neg, add_comm (-1 : ℤ), add_assoc] using
            h.component_mem_piece r hy b db hb)
        NN.taylor_tmul_of_tprod (q := -1)
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx d a ha,
    Finset.sum_congr rfl fun k hk ↦
      AInfinityRightModule.apply_comp_subword_of_mem
        (f := fun r ↦ MM.m (r + 1)) (h := fun r ↦ h.component r)
        MM.taylor_tmul_of_tprod
        (fun r y p hy b db hb ↦ MM.m_mem_piece r hy b db hb)
        h.taylor_tmul_of_tprod (q := 1)
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx d a ha,
    AInfinityRightModule.apply_coaugmentedBarDifferential_of_tprod h.taylor n
      ((MM.grading.shift 1).koszulTwist 1 x) (fun i : Fin n ↦ a i),
    Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun s hs ↦
      AInfinityRightModule.apply_algebra_splice_of_mem
        (f := fun r ↦ h.component r) h.taylor_tmul_of_tprod
        (by
          have := (Finset.mem_Icc.1 hs).2
          have := Finset.mem_range.1 hp
          omega) hx d a ha] at hE
  simp only [← Finset.smul_sum, ← smul_add, ← smul_sub] at hE
  -- Both sides carry the global suspension sign, which is an involution.
  simpa only [add_zero, Nat.succ_eq_add_one, negOnePowCast_smul_negOnePowCast_smul,
    ← sub_eq_add_neg] using congrArg (negOnePowCast R (n * e + suspExp n d) • ·) hE


/-! ### Homotopies from their unsuspended components -/

section OfComponentEquation

variable (c : (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N)
  (hc : ∀ (n : ℕ) {x : M} {p : ℤ}, x ∈ MM.grading.piece p → ∀ (a : Fin n → A) (d : Fin n → ℤ),
    (∀ i, a i ∈ AA.grading.piece (d i)) → c n x a ∈ NN.grading.piece (p + ∑ i, d i - n - 1))
  (F : (M ⊗[R] TensorWords R A) →ₗ[R] N)
  (hFc : ∀ (n : ℕ) (x : M) (a : Fin n → A),
    F (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) =
      c n (MM.grading.koszulTwist n x)
        fun i : Fin n ↦ AA.grading.koszulTwist ((n : ℤ) - 1 - i) (a i))
  (hE : ∀ (n : ℕ) {x : M} {e : ℤ}, x ∈ MM.grading.piece e → ∀ (d : ℕ → ℤ) (a : ℕ → A),
    (∀ i < n, a i ∈ AA.grading.piece (d i)) →
    evalNat (f.component n x) a - evalNat (g.component n x) a =
      ∑ k ∈ Finset.range (n + 1),
          negOnePowCast R (((k : ℤ) - 1) * ((n : ℤ) - k)) •
            evalNat (NN.m (n - k + 1) (evalNat (c k x) a)) (fun j ↦ a (k + j)) +
        (∑ k ∈ Finset.range (n + 1),
            negOnePowCast R (((k : ℤ) + 1) * ((n : ℤ) - k)) •
              evalNat (c (n - k) (evalNat (MM.m (k + 1) x) a)) (fun j ↦ a (k + j)) +
          ∑ p ∈ Finset.range n, ∑ s ∈ Finset.Icc 1 (n - p),
            negOnePowCast R ((p : ℤ) + 1 + s * ((n : ℤ) - p - s) +
                (2 - s) * (e + ∑ i ∈ Finset.range p, d i)) •
              evalNat (c (p + 1 + (n - p - s)) x)
                (replaceBlock a p s (evalNat (AA.m s) fun j ↦ a (p + j)))))

include hc in
/-- The degree hypothesis on the components, in the form `p + ∑ i, d i + (-1 - n)` used by the
suspension calculations, in which a homotopy has `q = -1`. -/
private theorem mem_piece_add_neg_one_sub (n : ℕ) {x : M} {p : ℤ} (hx : x ∈ MM.grading.piece p)
    (a : Fin n → A) (d : Fin n → ℤ) (ha : ∀ i, a i ∈ AA.grading.piece (d i)) :
    c n x a ∈ NN.grading.piece (p + ∑ i, d i + (-1 - n)) := by
  convert hc n hx a d ha using 2
  ring

include hc hFc hE in
/-- The Taylor map `F` of a family `c` of components of degree `-n - 1` on `n` algebra inputs
which satisfies the unsuspended homotopy equations between `f` and `g` satisfies, after its cofree
lift, the suspended homotopy equation. -/
private theorem taylor_sub_taylor_eq :
    f.taylor - g.taylor =
      NN.taylor ∘ₗ (Comodule.Hom.cofreeLift (C := TensorWords R A) F).toLinearMap +
        F ∘ₗ MM.barDifferential := by
  refine AInfinityRightModule.linearMap_ext_of_mem (GM := MM.grading) (GA := AA.grading)
    fun n x e hx d a ha ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.add_apply, f.taylor_tmul_of_tprod_of_mem n hx d a ha,
    g.taylor_tmul_of_tprod_of_mem n hx d a ha,
    taylor_cofreeLift_tmul_of_mem (mem_piece_add_neg_one_sub c hc) hFc n hx d a ha,
    apply_barDifferential_tmul_of_mem hFc n hx d a ha]
  simp only [← smul_add, ← smul_sub, ← sub_eq_add_neg]
  rw [hE n hx d a ha]

/-- **A homotopy of morphisms of right `A∞` modules from its unsuspended components.** A family
`c` of maps `c n : M ⊗ A^⊗n → N` of cohomological degree `-n - 1` which satisfies the unsuspended
homotopy equations of `TauCeti.AInfinityRightModuleHom.Homotopy.componentEquation` between `f` and
`g` on homogeneous inputs is the family of components of a homotopy from `f` to `g`
(`TauCeti.AInfinityRightModuleHom.Homotopy.component_ofComponentEquation`). The Taylor map `F` is
supplied together with its values on pure words, the components on Koszul-twisted inputs. -/
noncomputable def ofComponentEquation : Homotopy f g :=
  ofBarHomotopy (Comodule.Hom.cofreeLift F)
    (isHomogeneous_cofreeLift (AInfinityRightModule.isHomogeneous_of_apply_tmul_of_tprod hFc
      (mem_piece_add_neg_one_sub c hc)))
    (by
      rw [Comodule.Hom.cofreeCounit_comp_cofreeLift]
      exact taylor_sub_taylor_eq c hc F hFc hE)

/-- The Taylor map of the homotopy built from its components is the given Taylor map. -/
@[simp]
theorem taylor_ofComponentEquation : (ofComponentEquation c hc F hFc hE).taylor = F := by
  rw [ofComponentEquation, taylor_ofBarHomotopy, Comodule.Hom.cofreeCounit_comp_cofreeLift]

/-- The unsuspended components of the homotopy built from components `c` are `c`. -/
@[simp]
theorem component_ofComponentEquation : (ofComponentEquation c hc F hFc hE).component = c := by
  funext n
  ext x a
  have h := (ofComponentEquation c hc F hFc hE).taylor_tmul_of_tprod n
    (MM.grading.koszulTwist n x) fun i ↦ AA.grading.koszulTwist ((n : ℤ) - 1 - i) (a i)
  rw [taylor_ofComponentEquation, hFc] at h
  simpa only [InternalGrading.koszulTwist_koszulTwist] using h.symm

end OfComponentEquation

end Homotopy

end AInfinityRightModuleHom
end TauCeti
