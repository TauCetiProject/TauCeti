/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CellChainSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Homotopy

/-!
# Restriction of chain systems to a set of generators

Let `S` be a twisting chain system (`TauCeti.TwistingChainSystem`) on spaces `M x y` indexed by the
pairs of elements of a finite set `P`, and let `s` be a set of generators which the spaces never
leave: `M x y` is empty for `x ∈ s` and `y ∉ s`. Then the chains of `S` between generators of `s`
form a twisting chain system, for the composition maps through generators of `s`
(`TauCeti.TwistingChainSystem.restrict`): in the twisting equation at `x, y ∈ s`, the term of a
generator `z ∉ s` is a product with a chain of the empty space `M x z`.

In the same way, a continuation chain system (`TauCeti.ContinuationChainSystem`) from `S` to `S'`
on spaces `N x y`, with `N x y` empty for `x ∈ s` and `y ∉ t`, restricts to a continuation chain
system from the restriction of `S` to `s` to that of `S'` to `t`
(`TauCeti.ContinuationChainSystem.restrict`), and so does a parametrized chain system between two of
them (`TauCeti.ParametrizedChainSystem.restrict`). A homotopy between two twisting chain systems on
the spaces `M x y` restricts to a homotopy between their restrictions
(`TauCeti.TwistingChainSystem.Homotopy.restrict`), compatibly with the zero homotopy and with
composites (`TauCeti.TwistingChainSystem.Homotopy.restrict_refl`,
`TauCeti.TwistingChainSystem.Homotopy.restrict_trans`). A cell chain system over `S`
(`TauCeti.CellChainSystem`) restricts to one over the restriction of `S`, on the cells of the
generators of `s` (`TauCeti.CellChainSystem.restrict`).

A twisting cocycle can also be restricted to a set of generators
(`TauCeti.TwistingCocycle.restrict`). The restriction of the chain system is finer: to evaluate it
in a topological monoid, evaluation maps are needed on the spaces `M x y` with `x, y ∈ s` only. When
evaluation maps are given on all the spaces, the two restrictions agree
(`TauCeti.TwistingChainSystem.twistingCocycle_restrict`).

In Morse theory, `s` is the set of critical points in a sublevel of the function, or in a union of
path components of a sublevel, which the trajectories starting there never leave.

## Main definitions

* `TauCeti.TwistingChainSystem.restrict`: the restriction of a twisting chain system to a set of
  generators which its spaces never leave.
* `TauCeti.TwistingChainSystem.Homotopy.restrict`: the restriction of a homotopy of twisting chain
  systems.
* `TauCeti.ContinuationChainSystem.restrict`: the restriction of a continuation chain system.
* `TauCeti.ParametrizedChainSystem.restrict`: the restriction of a parametrized chain system.
* `TauCeti.CellChainSystem.restrict`: the restriction of a cell chain system.

## Main results

* `TauCeti.TwistingChainSystem.twistingCocycle_restrict`: the twisting cocycle of a restriction is
  the restriction of the twisting cocycle.
* `TauCeti.ContinuationChainSystem.IsRepresenting.restrict`: the restriction of a representing
  continuation chain system represents the restricted classes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6.
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain

universe u

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {R : Type*}
  [CommRing R] (s : Set P) [DecidablePred (· ∈ s)]

namespace TwistingChainSystem

/-- **The restriction of a twisting chain system** to a set `s` of generators which its spaces
never leave, `M x y` being empty for `x ∈ s` and `y ∉ s`: the chains of the spaces `M x y` with
`x, y ∈ s`, for the composition maps through generators of `s`. -/
def restrict (S : TwistingChainSystem ind ι R) (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) :
    TwistingChainSystem (P := s) (M := fun x y ↦ M x y) (fun x ↦ ind x) (fun x y z ↦ ι x y z)
      R where
  chain x y := S.chain x y
  mem_graded x y := S.mem_graded x y
  twisting x y := by
    rw [S.twisting, twistingChainSum_def, twistingChainSum_def]
    refine Finset.sum_congr_set s _ _ (fun _ _ ↦ rfl) fun z hz ↦ ?_
    have := hs x z x.property hz
    rw [Subsingleton.elim (S.chain x z) 0, map_zero, LinearMap.zero_apply, smul_zero]

/-- The chains of a restricted twisting chain system are the chains of the system. -/
@[simp]
theorem restrict_chain (S : TwistingChainSystem ind ι R)
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) (x y : s) :
    (S.restrict s hs).chain x y = S.chain x y :=
  (rfl)

/-- **The twisting cocycle of a restricted chain system is the restriction of the twisting
cocycle**, when the evaluation maps are defined on all the spaces. -/
theorem twistingCocycle_restrict {G : Type*} [Monoid G] [TopologicalSpace G]
    [ContinuousMul G] {q : ∀ x y, C(M x y, G)} (S : TwistingChainSystem ind ι R)
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y))
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v) :
    (S.restrict s hs).twistingCocycle (fun x y : s ↦ q x y) (fun x z y ↦ hq x z y) =
      (S.twistingCocycle q hq).restrict s
        ((S.twistingCocycle q hq).mul_eq_zero_of_forall_eq_zero fun x y hx hy ↦
          S.twistingCocycle_m_eq_zero_of_isEmpty hq (hs x y hx hy)) :=
  TwistingCocycle.ext fun x y ↦ by
    rw [twistingCocycle_m, TwistingCocycle.restrict_m, twistingCocycle_m, restrict_chain]

/-- **The restriction of a homotopy of twisting chain systems** to a set `s` of generators which the
spaces never leave, `M x y` being empty for `x ∈ s` and `y ∉ s`. It goes from the restriction of `S`
to `s` to that of `S'`. -/
def Homotopy.restrict {S S' : TwistingChainSystem ind ι R} (T : S.Homotopy S')
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) :
    (S.restrict s hs).Homotopy (S'.restrict s hs) where
  chain x y := T.chain x y
  mem_graded x y := T.mem_graded x y
  homotopy x y := by
    rw [T.homotopy, continuationChainSum_def, continuationChainSum_def, restrict_chain,
      restrict_chain]
    congr 2
    · refine Finset.sum_congr_set s _ _ (fun _ _ ↦ rfl) fun z hz ↦ ?_
      have := hs x z x.property hz
      rw [Subsingleton.elim (S.chain x z) 0, map_zero, LinearMap.zero_apply]
    · refine Finset.sum_congr_set s _ _ (fun _ _ ↦ rfl) fun z hz ↦ ?_
      have := hs x z x.property hz
      rw [Subsingleton.elim (T.chain x z) 0, map_zero, LinearMap.zero_apply, smul_zero]

/-- The chains of a restricted homotopy are the chains of the homotopy. -/
@[simp]
theorem Homotopy.restrict_chain {S S' : TwistingChainSystem ind ι R} (T : S.Homotopy S')
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) (x y : s) :
    (T.restrict s hs).chain x y = T.chain x y :=
  (rfl)

/-- The restriction of the zero homotopy is the zero homotopy. -/
@[simp]
theorem Homotopy.restrict_refl (S : TwistingChainSystem ind ι R)
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) :
    (Homotopy.refl S).restrict s hs = .refl (S.restrict s hs) :=
  Homotopy.ext fun x y ↦ by rw [restrict_chain, refl_chain, refl_chain]

/-- **The restriction of a composite of homotopies is the composite of the restrictions**: the
terms of the composite through a generator `z ∉ s` vanish, the spaces `M x z` being empty. -/
@[simp]
theorem Homotopy.restrict_trans {S S' S'' : TwistingChainSystem ind ι R} (T : S.Homotopy S')
    (T' : S'.Homotopy S'') (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
      ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c)))
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) :
    (T.trans T' hι).restrict s hs =
      (T.restrict s hs).trans (T'.restrict s hs) fun x w z y ↦ hι x w z y := by
  refine Homotopy.ext fun x y ↦ ?_
  simp only [restrict_chain, trans_chain]
  refine congrArg (T.chain x y + T'.chain x y + ·) (Finset.sum_congr_set s
    (fun z ↦ cubicalChainSumPairing R (ι x z y) (T.chain x z) (T'.chain z y))
    (fun z ↦ cubicalChainSumPairing R (ι x z y) (T.chain x z) (T'.chain z y))
    (fun _ _ ↦ rfl) fun z hz ↦ ?_)
  have := hs x z x.property hz
  rw [Subsingleton.elim (T.chain x z) 0, map_zero, LinearMap.zero_apply]

end TwistingChainSystem

namespace ContinuationChainSystem

variable {Q : Type*} [Fintype Q] {indQ : Q → ℤ} {M' : Q → Q → Type*}
  [∀ x y, TopologicalSpace (M' x y)] {N : P → Q → Type*} [∀ x y, TopologicalSpace (N x y)]
  {κ : ∀ x y z, C(M x y × N y z, N x z)} {κ' : ∀ x y z, C(N x y × M' y z, N x z)}
  {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
  {S : TwistingChainSystem ind ι R} {S' : TwistingChainSystem indQ ι' R}
  (t : Set Q) [DecidablePred (· ∈ t)]

/-- **The restriction of a continuation chain system** to sets `s` and `t` of generators which the
spaces never leave: `M x y` is empty for `x ∈ s` and `y ∉ s`, `M' x y` for `x ∈ t` and `y ∉ t`,
and `N x y` for `x ∈ s` and `y ∉ t`. It goes from the restriction of `S` to `s` to that of `S'` to
`t`. -/
def restrict (T : ContinuationChainSystem κ κ' S S')
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) (ht : ∀ x y, x ∈ t → y ∉ t → IsEmpty (M' x y))
    (hst : ∀ x y, x ∈ s → y ∉ t → IsEmpty (N x y)) :
    ContinuationChainSystem (P := s) (Q := t) (N := fun x y ↦ N x y) (fun x y z ↦ κ x y z)
      (fun x y z ↦ κ' x y z) (S.restrict s hs) (S'.restrict t ht) where
  chain x y := T.chain x y
  mem_graded x y := T.mem_graded x y
  continuation x y := by
    rw [T.continuation, continuationChainSum_def, continuationChainSum_def]
    congr 1
    · refine Finset.sum_congr_set s _ _ (fun _ _ ↦ rfl) fun z hz ↦ ?_
      have := hs x z x.property hz
      rw [Subsingleton.elim (S.chain x z) 0, map_zero, LinearMap.zero_apply]
    · refine Finset.sum_congr_set t _ _ (fun _ _ ↦ rfl) fun z hz ↦ ?_
      have := hst x z x.property hz
      rw [Subsingleton.elim (T.chain x z) 0, map_zero, LinearMap.zero_apply, smul_zero]

/-- The chains of a restricted continuation chain system are the chains of the system. -/
@[simp]
theorem restrict_chain (T : ContinuationChainSystem κ κ' S S')
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) (ht : ∀ x y, x ∈ t → y ∉ t → IsEmpty (M' x y))
    (hst : ∀ x y, x ∈ s → y ∉ t → IsEmpty (N x y)) (x : s) (y : t) :
    (T.restrict s t hs ht hst).chain x y = T.chain x y :=
  (rfl)

/-- **A restriction of a representing continuation chain system represents the restricted
classes.** -/
theorem IsRepresenting.restrict {N : P → Q → TopCat.{u}} {κ : ∀ x y z, C(M x y × N y z, N x z)}
    {κ' : ∀ x y z, C(N x y × M' y z, N x z)} {k : Type u} [CommRing k]
    {S : TwistingChainSystem ind ι k} {S' : TwistingChainSystem indQ ι' k}
    {A : ∀ x y, Set (N x y)}
    {ν : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
      (ind x - indQ y).toNat} {T : ContinuationChainSystem κ κ' S S'} (hT : T.IsRepresenting A ν)
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) (ht : ∀ x y, x ∈ t → y ∉ t → IsEmpty (M' x y))
    (hst : ∀ x y, x ∈ s → y ∉ t → IsEmpty (N x y)) :
    (T.restrict s t hs ht hst).IsRepresenting (N := fun (x : s) (y : t) ↦ N x y)
      (fun x y ↦ A x y) fun x y ↦ ν x y :=
  (isRepresenting_iff (N := fun (x : s) (y : t) ↦ N x y) _ _).2 fun x y hxy ↦
    (T.restrict_chain s t hs ht hst x y).symm ▸ (T.isRepresenting_iff ν).1 hT x y hxy

end ContinuationChainSystem

namespace ParametrizedChainSystem

variable {Q : Type*} [Fintype Q] {indQ : Q → ℤ} {M' : Q → Q → Type*}
  [∀ x y, TopologicalSpace (M' x y)] {N₀ N₁ H : P → Q → Type*}
  [∀ x y, TopologicalSpace (N₀ x y)] [∀ x y, TopologicalSpace (N₁ x y)]
  [∀ x y, TopologicalSpace (H x y)] {κ₀ : ∀ x y z, C(M x y × N₀ y z, N₀ x z)}
  {κ₀' : ∀ x y z, C(N₀ x y × M' y z, N₀ x z)} {κ₁ : ∀ x y z, C(M x y × N₁ y z, N₁ x z)}
  {κ₁' : ∀ x y z, C(N₁ x y × M' y z, N₁ x z)} {κH : ∀ x y z, C(M x y × H y z, H x z)}
  {κH' : ∀ x y z, C(H x y × M' y z, H x z)} {j₀ : ∀ x y, C(N₀ x y, H x y)}
  {j₁ : ∀ x y, C(N₁ x y, H x y)} {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
  {S : TwistingChainSystem ind ι R} {S' : TwistingChainSystem indQ ι' R}
  {T₀ : ContinuationChainSystem κ₀ κ₀' S S'} {T₁ : ContinuationChainSystem κ₁ κ₁' S S'}
  (t : Set Q) [DecidablePred (· ∈ t)]

/-- **The restriction of a parametrized chain system** to sets `s` and `t` of generators which the
spaces never leave: `M x y` is empty for `x ∈ s` and `y ∉ s`, `M' x y` for `x ∈ t` and `y ∉ t`, and
`H x y` for `x ∈ s` and `y ∉ t`. The spaces `N₀ x y` and `N₁ x y` map to `H x y`, so they are then
empty as well. It goes from the restriction of `T₀` to that of `T₁`. -/
def restrict (η : ParametrizedChainSystem κH κH' j₀ j₁ T₀ T₁)
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) (ht : ∀ x y, x ∈ t → y ∉ t → IsEmpty (M' x y))
    (hst : ∀ x y, x ∈ s → y ∉ t → IsEmpty (H x y)) :
    ParametrizedChainSystem (P := s) (Q := t) (H := fun x y ↦ H x y) (fun x y z ↦ κH x y z)
      (fun x y z ↦ κH' x y z) (fun x y ↦ j₀ x y) (fun x y ↦ j₁ x y)
      (T₀.restrict s t hs ht fun x y hx hy ↦
        have := hst x y hx hy; Function.isEmpty (j₀ x y))
      (T₁.restrict s t hs ht fun x y hx hy ↦
        have := hst x y hx hy; Function.isEmpty (j₁ x y)) where
  chain x y := η.chain x y
  mem_graded x y := η.mem_graded x y
  parametrized x y := by
    rw [η.parametrized, parametrizedChainSum_def, parametrizedChainSum_def]
    congr 1
    · refine congrArg _ (Finset.sum_congr_set s _ _ (fun _ _ ↦ rfl) fun z hz ↦ ?_)
      have := hs x z x.property hz
      rw [Subsingleton.elim (S.chain x z) 0, map_zero, LinearMap.zero_apply, smul_zero]
    · refine Finset.sum_congr_set t _ _ (fun _ _ ↦ rfl) fun z hz ↦ ?_
      have := hst x z x.property hz
      rw [Subsingleton.elim (η.chain x z) 0, map_zero, LinearMap.zero_apply, smul_zero]

/-- The chains of a restricted parametrized chain system are the chains of the system. -/
@[simp]
theorem restrict_chain (η : ParametrizedChainSystem κH κH' j₀ j₁ T₀ T₁)
    (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) (ht : ∀ x y, x ∈ t → y ∉ t → IsEmpty (M' x y))
    (hst : ∀ x y, x ∈ s → y ∉ t → IsEmpty (H x y)) (x : s) (y : t) :
    (η.restrict s t hs ht hst).chain x y = η.chain x y :=
  (rfl)

end ParametrizedChainSystem

namespace CellChainSystem

variable {U : P → Type*} [∀ x, TopologicalSpace (U x)] {κ : ∀ x y, C(M x y × U y, U x)}
  {S : TwistingChainSystem ind ι R}

/-- **The restriction of a cell chain system** to a set `s` of generators which the spaces `M x y`
never leave, `M x y` being empty for `x ∈ s` and `y ∉ s`: the chains of the cells `U x` with
`x ∈ s`, over the restriction of `S` to `s`. -/
def restrict (C : CellChainSystem κ S) (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y)) :
    CellChainSystem (P := s) (U := fun x ↦ U x) (fun x y ↦ κ x y) (S.restrict s hs) where
  chain x := C.chain x
  mem_graded x := C.mem_graded x
  differential_chain x := by
    rw [C.differential_chain, cellChainSum_def, cellChainSum_def]
    refine Finset.sum_congr_set s _ _ (fun _ _ ↦ rfl) fun y hy ↦ ?_
    have := hs x y x.property hy
    rw [Subsingleton.elim (S.chain x y) 0, map_zero, LinearMap.zero_apply]

/-- The chains of a restricted cell chain system are the chains of the system. -/
@[simp]
theorem restrict_chain (C : CellChainSystem κ S) (hs : ∀ x y, x ∈ s → y ∉ s → IsEmpty (M x y))
    (x : s) : (C.restrict s hs).chain x = C.chain x :=
  (rfl)

end CellChainSystem

end TauCeti
