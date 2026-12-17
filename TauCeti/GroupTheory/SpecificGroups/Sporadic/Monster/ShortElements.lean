/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.StandardAut
public import TauCeti.RepresentationTheory.OddSupported
import TauCeti.Data.Set.Card

/-!
# The short elements of Conway's group `Q_x` and the module `98280_x`

Conway's construction of the Monster realizes the centralizer `G_x0` of an involution, of shape
`2^{1+24}.Co₁`, on a space of dimension `196884 = 300 + 98280 + 98304`. Its normal subgroup is
the extraspecial group `Q_x` of order `2 ^ 25`, the diagonal extension
`TauCeti.BinaryCode.CodeLoop.DiagonalExtension` of the Parker loop, whose quotient by the centre
`{1, x_{-1}}` is the Leech lattice modulo two
(`TauCeti.BinaryGolay.leechModTwoHom`). This file constructs the middle summand `98280_x`.

An element of `Q_x` is *short* when its image in `Λ / 2Λ` is the class of a minimal vector of the
Leech lattice. There are `196560` short elements (`TauCeti.BinaryGolay.ncard_shortElements`),
two above each of the `98280` classes of minimal vectors, and they are permuted by the inner
automorphisms of `Q_x` and by the standard automorphisms of the Parker loop.

The module `98280_x` has one vector `X_r` for each short element `r`, with `X_{x_{-1} r} = -X_r`.
It is realized here as the module `TauCeti.BinaryGolay.shortModule` of the functions `f` on `Q_x`
that vanish outside the short elements and satisfy `f (x_{-1} * r) = -f r`; the vector `X_r` is
the function `TauCeti.oddSingle` with value `1` at `r` and `-1` at `x_{-1} * r`. It is free of
rank `98280` (`TauCeti.BinaryGolay.finrank_shortModule`), not `196560`: the vectors of a pair
`{r, x_{-1} r}` are proportional.

The automorphisms of `Q_x` preserving the short elements form the group
`TauCeti.BinaryGolay.shortAut`. It acts on `98280_x` by `X_r ↦ X_{α r}`
(`TauCeti.BinaryGolay.shortRep`, `TauCeti.BinaryGolay.shortRep_apply_oddSingle`). The inner
automorphisms belong to it, and conjugation by `y` multiplies `X_r` by the sign
`(-1) ^ ⟨v, w⟩`, for the inner product modulo two of the images `v` of `r` and `w` of `y` in
`Λ / 2Λ` (`TauCeti.BinaryGolay.shortRep_conj_apply`): the group `Q_x` acts diagonally. The
standard automorphisms of the Parker loop belong to it as well
(`TauCeti.BinaryGolay.toMulAut_mem_shortAut`).

The elements of `Q_x` commuting with an element `r` act on `98280_x` by signs, and for every
short element `x` other than `r` and `x_{-1} r` one of them negates `X_x`. So, when
multiplication by `2` is injective on the ring of coefficients, the vectors of `98280_x` fixed by
a set of automorphisms that fix a short element `r` and include the conjugations by the elements
commuting with `r` are the vectors `c X_r`, the functions `TauCeti.oddSingle` at `r` with value
`c` (`TauCeti.BinaryGolay.forall_shortRep_apply_eq_iff_exists_oddSingle`). The theorem is stated
for every element `r` of `Q_x`; when `r` is not short, a function `TauCeti.oddSingle` at `r`
belongs to `98280_x` only if it is zero, so zero is the only fixed vector. This is the part in
`98280_x` of Lemma 2.1 of Höhn and Seysen, which describes the vectors fixed by the centralizer
of `x_r` in `G_x0` for a short element `r`.

## Main definitions

* `TauCeti.BinaryGolay.shortElements`: the short elements of `Q_x`.
* `TauCeti.BinaryGolay.shortModule`: the module `98280_x`.
* `TauCeti.BinaryGolay.shortAut`: the automorphisms of `Q_x` preserving the short elements.
* `TauCeti.BinaryGolay.shortRep`: the representation of these automorphisms on `98280_x`.

## Main results

* `TauCeti.BinaryGolay.ncard_shortElements`: there are `196560` short elements.
* `TauCeti.BinaryGolay.notMem_center_of_mem_shortElements`: a short element is not central.
* `TauCeti.BinaryGolay.finrank_shortModule`: the module `98280_x` is free of rank `98280`.
* `TauCeti.BinaryGolay.conj_mem_shortAut`, `TauCeti.BinaryGolay.toMulAut_mem_shortAut`: the inner
  automorphisms of `Q_x` and the standard automorphisms of the Parker loop preserve the short
  elements.
* `TauCeti.BinaryGolay.shortRep_conj_apply`: the group `Q_x` acts on `98280_x` by the signs
  `(-1) ^ ⟨v, w⟩`.
* `TauCeti.BinaryGolay.forall_shortRep_apply_eq_iff_exists_oddSingle`: the vectors of `98280_x`
  fixed by the centralizer of a short element `r` of `Q_x` are the vectors `c X_r`, when
  multiplication by `2` is injective on the ring of coefficients; when `r` is not short, zero is
  the only one.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540, §§4–6.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic
open scoped Pointwise

variable {R : Type*} [Ring R] {θ : LoopFactorSet code}

/-! ### The short elements -/

variable (θ) in
/-- The **short elements** of Conway's group `Q_x`: the elements whose image in the Leech lattice
modulo two is the class of a minimal vector, a vector of norm `4`. -/
def shortElements : Set (DiagonalExtension θ) :=
  {x | (leechModTwoHom θ x).toAdd ∈ leechLattice.normClassesModTwo 4}

/-- An element of `Q_x` is short exactly when its image in the Leech lattice modulo two is the
class of a minimal vector. -/
theorem mem_shortElements_iff {x : DiagonalExtension θ} :
    x ∈ shortElements θ ↔ (leechModTwoHom θ x).toAdd ∈ leechLattice.normClassesModTwo 4 :=
  Iff.rfl

variable (θ) in
/-- The short elements of `Q_x` are the preimage of the classes of the minimal vectors under the
homomorphism from `Q_x` onto the Leech lattice modulo two. -/
theorem shortElements_eq_preimage :
    shortElements θ =
      leechModTwoHom θ ⁻¹' (Multiplicative.toAdd ⁻¹' leechLattice.normClassesModTwo 4) :=
  (rfl)

/-- The product of the central element `x_{-1}` with `x` is short exactly when `x` is. -/
@[simp]
theorem ofLoop_neg_one_mul_mem_shortElements_iff {x : DiagonalExtension θ} :
    DiagonalExtension.ofLoop (-1) * x ∈ shortElements θ ↔ x ∈ shortElements θ := by
  rw [mem_shortElements_iff, mem_shortElements_iff, (leechModTwoHom_eq_iff θ).mpr (Or.inr rfl)]

/-- A conjugate of `x` in `Q_x` is short exactly when `x` is: the two have the same image in the
Leech lattice modulo two. -/
@[simp]
theorem mul_mul_inv_mem_shortElements_iff {x y : DiagonalExtension θ} :
    y * x * y⁻¹ ∈ shortElements θ ↔ x ∈ shortElements θ := by
  rw [mem_shortElements_iff, mem_shortElements_iff, map_mul (leechModTwoHom θ),
    map_mul (leechModTwoHom θ), map_inv (leechModTwoHom θ), mul_inv_cancel_comm]

/-- The image of `x` under a standard automorphism of the loop is short exactly when `x` is: the
standard automorphism acts on the Leech lattice modulo two through `Co₁`, which preserves the
classes of the minimal vectors. -/
@[simp]
theorem smul_mem_shortElements_iff (p : standardAut θ) {x : DiagonalExtension θ} :
    p • x ∈ shortElements θ ↔ x ∈ shortElements θ := by
  rw [mem_shortElements_iff, leechModTwoHom_smul, toAdd_ofAdd,
    Co1.smul_mem_normClassesModTwo_four_iff, mem_shortElements_iff]

/-- **A short element of `Q_x` is not central**: the centre of `Q_x` is the kernel of the
homomorphism onto the Leech lattice modulo two, and the class of a minimal vector is not zero. -/
theorem notMem_center_of_mem_shortElements {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    x ∉ Subgroup.center (DiagonalExtension θ) := fun hc ↦ by
  rw [← ker_leechModTwoHom, MonoidHom.mem_ker] at hc
  rw [mem_shortElements_iff, hc, toAdd_one] at hx
  have h0 : (0 : QuotSMulTop (2 : ℤ) leechLattice) ∈ leechLattice.normClassesModTwo 0 :=
    leechLattice.mem_normClassesModTwo.mpr ⟨0, by simp, Submodule.Quotient.mk_zero _⟩
  exact Set.disjoint_left.mp
    (disjoint_normClassesModTwo_leechLattice (by norm_num) (by norm_num)) h0 hx

variable (θ) in
/-- **Conway's group `Q_x` has `196560` short elements**, two above each of the `98280` classes
of minimal vectors of the Leech lattice modulo two. -/
theorem ncard_shortElements : (shortElements θ).ncard = 196560 := by
  rw [shortElements_eq_preimage,
    Set.ncard_preimage_eq_two_mul_ncard (σ := (DiagonalExtension.ofLoop (-1) * ·))
      (fun _ _ ↦ leechModTwoHom_eq_iff θ)
      (fun _ ↦ mul_ne_right.mpr DiagonalExtension.ofLoop_neg_one_ne_one)
      fun b _ ↦ leechModTwoHom_surjective θ b,
    Set.ncard_preimage_of_injective_subset_range Multiplicative.toAdd.injective
      fun b _ ↦ Multiplicative.toAdd.surjective b,
    ncard_normClassesModTwo_four_leechLattice]

/-! ### The module `98280_x` -/

section Module

variable (R θ) in
/-- **The module `98280_x` of Conway's construction of the Monster**: the functions `f` on
Conway's group `Q_x` that vanish outside the short elements and change sign under multiplication
by the central element, `f (x_{-1} * r) = -f r`. Conway's vector `X_r`, for a short element `r`,
is the function `TauCeti.oddSingle` with value `1` at `r` and `-1` at `x_{-1} * r`. -/
abbrev shortModule : Submodule R (DiagonalExtension θ → R) :=
  oddSupported R R (DiagonalExtension.ofLoop (-1) * ·) (shortElements θ)

/-- A function in the module `98280_x` takes the sign `(-1) ^ a` under multiplication of its
argument by the central element `x_{-1} ^ a`. -/
theorem apply_ofLoop_ofSign_mul_of_mem_shortModule {f : DiagonalExtension θ → R}
    (hf : f ∈ shortModule R θ) (a : ZMod 2) (x : DiagonalExtension θ) :
    f (DiagonalExtension.ofLoop (ofSign a) * x) = (-1 : ℤˣ) ^ a • f x := by
  obtain rfl | rfl := ZMod.eq_zero_or_eq_one a
  · simp
  · simpa [ofSign_one] using apply_map_of_mem_oddSupported hf x

variable (R θ) in
/-- The module `98280_x` is isomorphic to the functions on the classes of the minimal vectors of
the Leech lattice modulo two, by restriction to a set of short elements with one element above
each class. -/
theorem nonempty_shortModule_linearEquiv :
    Nonempty (shortModule R θ ≃ₗ[R] (leechLattice.normClassesModTwo 4 → R)) := by
  obtain ⟨e⟩ := nonempty_oddSupported_preimage_linearEquiv R R
    (B := Multiplicative.toAdd ⁻¹' leechLattice.normClassesModTwo 4)
    (fun _ _ ↦ leechModTwoHom_eq_iff θ)
    (fun _ ↦ mul_ne_right.mpr DiagonalExtension.ofLoop_neg_one_ne_one)
    fun b _ ↦ leechModTwoHom_surjective θ b
  rw [← shortElements_eq_preimage] at e
  exact ⟨e.trans (LinearEquiv.funCongrLeft R R
    (Multiplicative.ofAdd.subtypeEquiv fun _ ↦ by simp))⟩

instance instFreeShortModule : Module.Free R (shortModule R θ) :=
  (nonempty_shortModule_linearEquiv R θ).elim fun e ↦ Module.Free.of_equiv e.symm

instance instFiniteShortModule : Module.Finite R (shortModule R θ) :=
  (nonempty_shortModule_linearEquiv R θ).elim fun e ↦ Module.Finite.equiv e.symm

variable (R θ) in
/-- **The module `98280_x` has rank `98280`**, the number of antipodal pairs of minimal vectors
of the Leech lattice, and half the number of short elements of `Q_x`. -/
theorem finrank_shortModule [StrongRankCondition R] :
    Module.finrank R (shortModule R θ) = 98280 := by
  obtain ⟨e⟩ := nonempty_shortModule_linearEquiv R θ
  have : Fintype (leechLattice.normClassesModTwo 4) := Fintype.ofFinite _
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, ncard_normClassesModTwo_four_leechLattice]

end Module

/-! ### The automorphisms preserving the short elements -/

variable (θ) in
/-- The group of the automorphisms of Conway's group `Q_x` that preserve the set of short
elements. It contains the inner automorphisms and the standard automorphisms of the loop. -/
def shortAut : Subgroup (MulAut (DiagonalExtension θ)) :=
  MulAction.stabilizer (MulAut (DiagonalExtension θ)) (shortElements θ)

/-- An automorphism of `Q_x` belongs to `TauCeti.BinaryGolay.shortAut` exactly when it preserves
the short elements. -/
theorem mem_shortAut_iff {α : MulAut (DiagonalExtension θ)} :
    α ∈ shortAut θ ↔ ∀ x, α x ∈ shortElements θ ↔ x ∈ shortElements θ :=
  MulAction.mem_stabilizer_set

variable (θ) in
/-- **The inner automorphisms of `Q_x` preserve the short elements.** -/
theorem conj_mem_shortAut (y : DiagonalExtension θ) : MulAut.conj y ∈ shortAut θ :=
  mem_shortAut_iff.mpr fun _ ↦ mul_mul_inv_mem_shortElements_iff

/-- **The standard automorphisms of the loop preserve the short elements of `Q_x`.** -/
theorem toMulAut_mem_shortAut (p : standardAut θ) :
    MulDistribMulAction.toMulAut (standardAut θ) (DiagonalExtension θ) p ∈ shortAut θ :=
  mem_shortAut_iff.mpr fun _ ↦ smul_mem_shortElements_iff p

/-! ### The representation on `98280_x` -/

section Representation

variable (R θ) in
/-- **The representation on `98280_x` of the automorphisms of `Q_x` preserving the short
elements**, by translation of functions: `(α • f) r = f (α⁻¹ r)`. It carries Conway's vector
`X_r` to `X_{α r}`. -/
def shortRep : Representation R (shortAut θ) (shortModule R θ) :=
  oddSupportedRep R R (fun (α : shortAut θ) x ↦ by simp [Subgroup.smul_def])
    fun (α : shortAut θ) x hx ↦ (mem_shortAut_iff.mp α.property x).mpr hx

/-- The representation on `98280_x`: `(α • f) r = f (α⁻¹ r)`. -/
@[simp]
theorem shortRep_apply (α : shortAut θ) (f : shortModule R θ) (x : DiagonalExtension θ) :
    (shortRep R θ α f : DiagonalExtension θ → R) x =
      (f : DiagonalExtension θ → R) ((α : MulAut (DiagonalExtension θ))⁻¹ x) := by
  simp [shortRep, Subgroup.smul_def]

variable [DecidableEq (DiagonalExtension θ)]

/-- Conway's vector `X_r` of a short element `r`, scaled by `c`, lies in the module
`98280_x`. -/
theorem oddSingle_mem_shortModule {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) (c : R) :
    oddSingle (DiagonalExtension.ofLoop (-1) * ·) x c ∈ shortModule R θ :=
  oddSingle_mem_oddSupported
    (fun y ↦ by simp [← mul_assoc, DiagonalExtension.ofLoop_neg_one_mul_self]) hx
    (ofLoop_neg_one_mul_mem_shortElements_iff.mpr hx) c

/-- **The automorphisms of `Q_x` preserving the short elements permute Conway's vectors**: the
automorphism `α` carries the vector `X_r` to `X_{α r}`. -/
theorem shortRep_apply_oddSingle (α : shortAut θ) {x : DiagonalExtension θ} {c : R}
    (h : oddSingle (DiagonalExtension.ofLoop (-1) * ·) x c ∈ shortModule R θ) :
    (shortRep R θ α ⟨_, h⟩ : DiagonalExtension θ → R) =
      oddSingle (DiagonalExtension.ofLoop (-1) * ·) ((α : MulAut (DiagonalExtension θ)) x) c :=
  oddSupportedRep_apply_oddSingle _ _ α h

end Representation

section Conj

/-- **Conway's group `Q_x` acts diagonally on `98280_x`**: conjugation by `y` multiplies the
value at `x` of a function in `98280_x` by the sign `(-1) ^ ⟨v, w⟩`, for the inner product
modulo two of the images `v` of `x` and `w` of `y` in the Leech lattice modulo two. -/
theorem shortRep_conj_apply (y : DiagonalExtension θ) (f : shortModule R θ)
    (x : DiagonalExtension θ) :
    (shortRep R θ ⟨MulAut.conj y, conj_mem_shortAut θ y⟩ f : DiagonalExtension θ → R) x =
      (-1 : ℤˣ) ^ QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
        (leechModTwoHom θ x).toAdd (leechModTwoHom θ y).toAdd •
          (f : DiagonalExtension θ → R) x := by
  rw [shortRep_apply, MulAut.conj_inv_apply, DiagonalExtension.inv_mul_mul_eq_ofLoop_ofSign_mul,
    ← polar_reduceModTwo_leechModTwoHom, apply_ofLoop_ofSign_mul_of_mem_shortModule f.property]

/-- A standard automorphism `p` of the loop acts on `98280_x` by translation of functions by the
action of `p` on `Q_x`. -/
theorem shortRep_toMulAut_apply (p : standardAut θ) (f : shortModule R θ)
    (x : DiagonalExtension θ) :
    (shortRep R θ ⟨MulDistribMulAction.toMulAut (standardAut θ) (DiagonalExtension θ) p,
      toMulAut_mem_shortAut p⟩ f : DiagonalExtension θ → R) x =
      (f : DiagonalExtension θ → R) (p⁻¹ • x) := by
  rw [shortRep_apply, ← map_inv, MulDistribMulAction.toMulAut_apply,
    MulDistribMulAction.toMulEquiv_apply]

end Conj

/-! ### The vectors fixed by the centralizer of an element -/

section Fixed

variable [DecidableEq (DiagonalExtension θ)]

/-- **The vectors of `98280_x` fixed by the centralizer of an element of `Q_x`.** Let `r` be an
element of `Q_x` and let `T` be a set of automorphisms of `Q_x` preserving the short elements,
all of which fix `r`, and among which are the conjugations by the elements of `Q_x` commuting
with `r`. When multiplication by `2` is injective on `R`, the vectors of `98280_x` fixed by every
automorphism in `T` are exactly Conway's vector `X_r` scaled by the elements `c` of `R`, the
functions `TauCeti.oddSingle` at `r` with value `c`; when `r` is not short, only the zero
function among them lies in `98280_x`. For a short element `r` this is the part in `98280_x` of
the description of the vectors fixed by the centralizer of `x_r` in Conway's group
`2^{1+24}.Co₁` (Höhn–Seysen, Lemma 2.1). -/
theorem forall_shortRep_apply_eq_iff_exists_oddSingle
    {r : DiagonalExtension θ} {T : Set (shortAut θ)}
    (hT : ∀ y, Commute y r → (⟨MulAut.conj y, conj_mem_shortAut θ y⟩ : shortAut θ) ∈ T)
    (hfix : ∀ α ∈ T, (α : MulAut (DiagonalExtension θ)) r = r) (h2 : IsLeftRegular (2 : R))
    (f : shortModule R θ) :
    (∀ α ∈ T, shortRep R θ α f = f) ↔
      ∃ c : R, (f : DiagonalExtension θ → R) =
        oddSingle (DiagonalExtension.ofLoop (-1) * ·) r c := by
  simp only [shortRep]
  refine forall_oddSupportedRep_apply_eq_iff_exists_oddSingle _ _ h2.isSMulRegular
    (fun α hα ↦ by simpa [Subgroup.smul_def] using hfix α hα) (fun x hx hxr hxr' ↦ ?_) f
  -- A short element is not central, because the class of a minimal vector is not zero.
  have hxc : x ∉ Subgroup.center (DiagonalExtension θ) := fun hc ↦ by
    rw [← ker_leechModTwoHom, MonoidHom.mem_ker] at hc
    rw [mem_shortElements_iff, hc, toAdd_one] at hx
    have h0 : (0 : QuotSMulTop (2 : ℤ) leechLattice) ∈ leechLattice.normClassesModTwo 0 :=
      leechLattice.mk_mem_normClassesModTwo (x := 0) (by simp)
    exact Set.disjoint_left.mp
      (disjoint_normClassesModTwo_leechLattice (by norm_num) (by norm_num)) h0 hx
  -- So some element commuting with `r` conjugates `x` to `x_{-1} * x`.
  obtain ⟨y, hy, hyx⟩ :=
    DiagonalExtension.exists_commute_and_mul_mul_inv_eq_ofLoop_neg_one_mul hxc hxr hxr'
  exact ⟨_, hT y hy, by simpa [Subgroup.smul_def] using hyx⟩

end Fixed

end TauCeti.BinaryGolay
