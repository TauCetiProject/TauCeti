/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# The incidence scheme of a standard periodic lattice chain

Let `O` be a commutative ring with an element `π` that is neither a zero divisor nor a unit (in the
application, a discrete valuation ring and a uniformizer), and let `e₀, …, e_{h-1}` be the standard
basis of `V = O[1/π]^h`. For `0 ≤ j < h` the *standard lattice*
`Λ_j = π O e₀ ⊕ ⋯ ⊕ π O e_{j-1} ⊕ O e_j ⊕ ⋯ ⊕ O e_{h-1}`
has the basis `π e₀, …, π e_{j-1}, e_j, …, e_{h-1}`, and `Λ₀ ⊋ Λ₁ ⊋ ⋯ ⊋ Λ_{h-1} ⊋ π Λ₀`.
A *standard periodic lattice chain* is given by a strictly increasing `a : Fin r → Fin h`:
it is the chain `Λ_{a 0} ⊋ Λ_{a 1} ⊋ ⋯ ⊋ Λ_{a (r-1)} ⊋ π Λ_{a 0}`, extended periodically by
`Λ_{a i + h} = π Λ_{a i}`.

Identify every lattice of the chain with `O^h` by its basis. The inclusion
`Λ_{a (i+1)} ⊆ Λ_{a i}` becomes the diagonal matrix with entry `π` at the basis vectors
`a i ≤ k < a (i+1)` and `1` elsewhere, and the periodicity map `π Λ_{a 0} ⊆ Λ_{a (r-1)}` becomes
the diagonal matrix with entry `π` at `k < a 0` and at `a (r-1) ≤ k`. In both cases the
entries `π` sit on the half-open cyclic interval from `a i` to the next lattice index
(`TauCeti.AlgebraicGeometry.standardChainStep`). For `r = 1` this interval is the whole circle,
and the periodicity map is multiplication by `π`.

These diagonal matrices make sense for every commutative ring `O` and every element `π`, and the
definitions and results below are stated in this generality. In general `Λ_j` only stands for a
copy of the free module `O^h`, and the diagonal matrices are *coordinate maps* between these
copies. They need not be injective if `π` is a zero divisor. For a nonzerodivisor `π` they are the
inclusions of lattices in `O[1/π]^h` described above.

The incidence scheme of the chain, for quotient rank `q`, is the transition scheme
(`TauCeti.AlgebraicGeometry.transitionScheme`) of these `r` diagonal endomorphisms of `O^h`, the
transition `i` going from the `(i+1)`st to the `i`th lattice, cyclically. Its points over an
`O`-algebra `A` are the families of submodules `F_i ⊆ A^h` with finite projective quotients of
rank `q` that are compatible with the inclusions of the chain and with its periodicity. When `O`
is a discrete valuation ring, this is the local model of Rapoport and Zink of `GL_h` for the
lattice chain and the minuscule cocharacter with weight-one subspaces of rank `h - q`. Its
flatness over `O` is reduced to a statement about `r` matrices of size `q` in
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.CyclicMatrix`
(`TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_flat`), and proved for `q = 1` in
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Rank.One`
(`TauCeti.AlgebraicGeometry.flat_standardChainScheme_one_hom`) and for `q = r = 2` in
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Rank.Two`
(`TauCeti.AlgebraicGeometry.flat_standardChainScheme_two_hom_fin_two`). For every `q` the scheme is
universally generalizing over `O`, and flat over a discrete valuation ring if its special fibre is
reduced, by `TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Generalizing`
(`TauCeti.AlgebraicGeometry.universally_generalizingMap_standardChainScheme_hom`,
`TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_isReduced_specialFiber`).
Its generic fibre is identified with the Grassmannian in
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.GenericFiber`
(`TauCeti.AlgebraicGeometry.isIso_pullback_map_standardChainProjection`).

The two checks proved here are that the transitions around one period compose to multiplication
by `π` (`TauCeti.AlgebraicGeometry.prod_ofFn_standardChainTransition`), which is the periodicity
of the chain, and that a chain of period one gives the Grassmannian of `O^h`
(`TauCeti.AlgebraicGeometry.isIso_transitionSchemeπ_standardChainTransition`).

## Main definitions

* `TauCeti.AlgebraicGeometry.standardChainStep a i`: the basis vectors rescaled by the `i`th
  transition of the chain `a`.
* `TauCeti.AlgebraicGeometry.standardChainTransition π a i`: the `i`th transition of the chain
  `a`, from the lattice `Λ_{a (i+1)}` to `Λ_{a i}`, in the standard bases.
* `TauCeti.AlgebraicGeometry.standardLatticeInclusion O π j`: the coordinate map from `Λ_j` to
  `Λ_0`, which is the inclusion of lattices if `π` is a nonzerodivisor.
* `TauCeti.AlgebraicGeometry.standardChainPeriodInclusion O π a i`: the coordinate map from
  `π Λ_{a 0}` to `Λ_{a i}`, which is the inclusion of lattices if `π` is a nonzerodivisor and
  `a 0 ≤ a i`.
* `TauCeti.AlgebraicGeometry.standardChainScheme O π q a`: the incidence scheme of the chain.

## Main results

* `TauCeti.AlgebraicGeometry.mem_standardChainStep_of_ne_last`,
  `TauCeti.AlgebraicGeometry.mem_standardChainStep_last`: the basis vectors rescaled by a
  transition.
* `TauCeti.AlgebraicGeometry.existsUnique_mem_standardChainStep`,
  `TauCeti.AlgebraicGeometry.exists_forall_mem_standardChainStep_iff_eq`: every basis vector is
  rescaled by exactly one transition of the period.
* `TauCeti.AlgebraicGeometry.mem_standardChainStep_id_iff`: the `i`th transition of the complete
  chain rescales only the basis vector `i`.
* `TauCeti.AlgebraicGeometry.rev_mem_standardChainStep_iff`,
  `TauCeti.AlgebraicGeometry.rev_mem_standardChainStep_iff_of_apply_sub_eq_neg`: the basis vectors
  rescaled by the transitions of the dual chain, and the case of a self-dual chain.
* `TauCeti.AlgebraicGeometry.piScalarRight_baseChange_standardChainTransition`: the base change of
  a transition to `A` is the diagonal matrix of the transition over `A`.
* `TauCeti.AlgebraicGeometry.prod_ofFn_standardChainTransition`: the transitions around one
  period compose to multiplication by `π`.
* `TauCeti.AlgebraicGeometry.standardLatticeInclusion_comp_standardChainTransition`: a transition
  is compatible with the coordinate maps to `Λ_0`, up to a factor `π` if it does not decrease the
  lattice index.
* `TauCeti.AlgebraicGeometry.map_standardChainPeriodInclusion_le`: for a strictly
  increasing chain, a family of submodules compatible with the transitions is compatible with the
  coordinate maps from `π Λ_{a 0}` to `Λ_{a i}`.
* `TauCeti.AlgebraicGeometry.isIso_transitionSchemeπ_standardChainTransition`: for a chain of
  period one, the incidence scheme is the Grassmannian.
* `TauCeti.AlgebraicGeometry.isIso_standardChainScheme_fin_zero_hom`: for the empty chain, the
  incidence scheme is the base.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the standard lattices and the coordinate description of their inclusions.
* G. Pappas, M. Rapoport, *Local models in the ramified case. I. The EL-case*, J. Algebraic
  Geom. 12 (2003), §1, for the standard lattice chains.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry

variable {h r : ℕ}

/-- The basis vectors rescaled by `π` in the `i`th transition of the standard lattice chain `a`,
from `Λ_{a (i+1)}` to `Λ_{a i}`: the half-open cyclic interval from `a i` to `a (i+1)`, with
indices taken cyclically. If `a i = a (i+1)`, as for a chain of period one, this interval is the
whole circle. -/
def standardChainStep (a : Fin r → Fin h) (i : Fin r) : Finset (Fin h) :=
  if a i < a (finRotate r i) then Finset.Ico (a i) (a (finRotate r i))
  else (Finset.Ico (a (finRotate r i)) (a i))ᶜ

/-- Membership in the step from `a i` to `a (i+1)`, by whether the lattice index grows. -/
theorem mem_standardChainStep_iff {a : Fin r → Fin h} {i : Fin r} {k : Fin h} :
    k ∈ standardChainStep a i ↔ if a i < a (finRotate r i) then a i ≤ k ∧ k < a (finRotate r i)
      else ¬(a (finRotate r i) ≤ k ∧ k < a i) := by
  rw [standardChainStep]
  split_ifs <;> simp only [Finset.mem_compl, Finset.mem_Ico]

/-- The `i`th transition rescales the basis vector `a i`. -/
@[simp]
theorem apply_mem_standardChainStep (a : Fin r → Fin h) (i : Fin r) :
    a i ∈ standardChainStep a i := by
  rw [mem_standardChainStep_iff]
  split_ifs with hi
  · exact ⟨le_rfl, hi⟩
  · exact fun h ↦ h.2.false

/-- Before the last index, the step of a strictly increasing chain is the interval from `a i` to
the next lattice index. -/
theorem mem_standardChainStep_of_ne_last {m : ℕ} {a : Fin (m + 1) → Fin h} (ha : StrictMono a)
    {i : Fin (m + 1)} (hi : i ≠ Fin.last m) {k : Fin h} :
    k ∈ standardChainStep a i ↔ a i ≤ k ∧ k < a (finRotate _ i) := by
  rw [mem_standardChainStep_iff, ite_eq_left (ha ((lt_finRotate_iff_ne_last i).2 hi))]

/-- If `a 0` is at most the last lattice index, as for a monotone chain, the last step, the
periodicity step, is the complement of the interval from `a 0` to the last lattice index. -/
theorem mem_standardChainStep_last {m : ℕ} {a : Fin (m + 1) → Fin h}
    (ha : a 0 ≤ a (Fin.last m)) {k : Fin h} :
    k ∈ standardChainStep a (Fin.last m) ↔ ¬(a 0 ≤ k ∧ k < a (Fin.last m)) := by
  rw [mem_standardChainStep_iff, finRotate_last, ite_eq_right (not_lt.2 ha)]

/-- **Every basis vector is rescaled by exactly one transition of the period.** The steps of a
standard lattice chain partition the basis vectors. -/
theorem existsUnique_mem_standardChainStep [NeZero r] {a : Fin r → Fin h} (ha : StrictMono a)
    (k : Fin h) : ∃! i, k ∈ standardChainStep a i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  -- every index but the last one is followed by a larger lattice index
  have hnext {i j : Fin (m + 1)} (hij : i < j) : a (finRotate _ i) ≤ a j := by
    refine ha.monotone ?_
    rw [Fin.le_def, coe_finRotate_of_ne_last (Fin.ne_last_of_lt hij)]
    exact hij
  have hstep {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :=
    mem_standardChainStep_of_ne_last (k := k) ha hi
  have hlast := mem_standardChainStep_last (k := k) (ha.monotone (Fin.zero_le _))
  -- two steps containing `k` coincide
  have hdisj {i j : Fin (m + 1)} (hij : i < j) (hi : k ∈ standardChainStep a i)
      (hj : k ∈ standardChainStep a j) : False := by
    have hi' := (hstep (Fin.ne_last_of_lt hij)).1 hi
    by_cases hjl : j = Fin.last m
    · subst hjl
      exact (hlast.1 hj) ⟨(ha.monotone (Fin.zero_le i)).trans hi'.1,
        hi'.2.trans_le (hnext hij)⟩
    · exact (((hstep hjl).1 hj).1.trans_lt hi'.2).not_ge (hnext hij)
  refine existsUnique_of_exists_of_unique ?_ fun i j hi hj ↦ ?_
  · by_cases hk : a 0 ≤ k ∧ k < a (Fin.last m)
    · -- `k` lies in the step of the last index `i` with `a i ≤ k`, which is not the last one
      let S := Finset.univ.filter fun j ↦ a j ≤ k
      have hS : S.Nonempty := ⟨0, by simp [S, hk.1]⟩
      have hiS : S.max' hS ∈ S := S.max'_mem hS
      have hil : S.max' hS ≠ Fin.last m := by
        intro hl
        rw [hl] at hiS
        exact (Finset.mem_filter.1 hiS).2.not_gt hk.2
      refine ⟨S.max' hS, (hstep hil).2 ⟨(Finset.mem_filter.1 hiS).2, lt_of_not_ge fun hle ↦ ?_⟩⟩
      exact ((lt_finRotate_iff_ne_last _).2 hil).not_ge
        (S.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩))
    · exact ⟨Fin.last m, hlast.2 hk⟩
  · rcases lt_trichotomy i j with hij | hij | hij
    · exact (hdisj hij hi hj).elim
    · exact hij
    · exact (hdisj hij hj hi).elim

/-- The steps of a standard lattice chain are the fibres of a function `s`: the basis vector `k` is
rescaled by the transition `s k` only. -/
theorem exists_forall_mem_standardChainStep_iff_eq [NeZero r] {a : Fin r → Fin h}
    (ha : StrictMono a) : ∃ s : Fin h → Fin r, ∀ i k, k ∈ standardChainStep a i ↔ i = s k := by
  choose s hs using existsUnique_mem_standardChainStep ha
  exact ⟨s, fun i k ↦ ⟨(hs k).2 i, fun h ↦ h ▸ (hs k).1⟩⟩

/-- The `i`th transition of the complete chain, with all the lattices `Λ_0, …, Λ_{h-1}`, rescales
only the basis vector `i`. -/
@[simp]
theorem mem_standardChainStep_id_iff {i k : Fin h} : k ∈ standardChainStep id i ↔ k = i := by
  have : NeZero h := i.neZero
  exact ⟨fun hk ↦ (existsUnique_mem_standardChainStep strictMono_id k).unique
    (apply_mem_standardChainStep id k) hk, fun hk ↦ hk ▸ apply_mem_standardChainStep id k⟩

/-- Reflecting `k ↦ h - 1 - k` reverses the half-open cyclic interval from `x` to `y` into the one
from `-y` to `-x`. -/
private theorem rev_mem_cyclicInterval_iff (x y k : Fin h) :
    (if x < y then x ≤ k.rev ∧ k.rev < y else ¬(y ≤ k.rev ∧ k.rev < x)) ↔
      (if -y < -x then -y ≤ k ∧ k < -x else ¬(-x ≤ k ∧ k < -y)) := by
  have : NeZero h := .of_pos x.pos
  simp only [Fin.lt_def, Fin.le_def, Fin.val_rev, Fin.val_neg, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> omega

/-- **The steps of the dual chain.** If `e j = e (j + 1) + 1` for all `j`, the basis vector `e_k`
is rescaled by the `j`th transition of the chain `j ↦ -a (e j)` exactly when `e_{h-1-k}` is
rescaled by the `e (j + 1)`th transition of the chain `a`. -/
theorem rev_mem_standardChainStep_iff {a : Fin r → Fin h} {e : Equiv.Perm (Fin r)}
    (he : ∀ j, e j = finRotate r (e (finRotate r j))) (j : Fin r) (k : Fin h) :
    k.rev ∈ standardChainStep a (e (finRotate r j)) ↔
      k ∈ standardChainStep (fun j ↦ -a (e j)) j := by
  rw [mem_standardChainStep_iff, mem_standardChainStep_iff, he j]
  exact rev_mem_cyclicInterval_iff _ _ k

/-- **Duality of the transitions of a self-dual chain.** If the duality `j ↦ -j` of lattice indices
sends the `i`th lattice of the chain to the `(c - i)`th one for every `i`, then the transitions `i`
and `c - 1 - i` are dual to each other: the first rescales `e_k` exactly when the second rescales
`e_{h-1-k}`. -/
theorem rev_mem_standardChainStep_iff_of_apply_sub_eq_neg [NeZero r] {a : Fin r → Fin h} {c : Fin r}
    (hc : ∀ i, a (c - i) = -a i) {i : Fin r} {k : Fin h} :
    k.rev ∈ standardChainStep a (c - 1 - i) ↔ k ∈ standardChainStep a i := by
  have : NeZero h := (a i).neZero
  have key := rev_mem_standardChainStep_iff (a := a) (e := Equiv.subLeft c)
    (fun j ↦ by simp only [finRotate_apply, Equiv.subLeft_apply]; abel) i k
  simpa only [finRotate_apply, Equiv.subLeft_apply, hc, neg_neg,
    show c - (i + 1) = c - 1 - i by abel] using key

variable {R : Type u} [CommRing R] (π : R)

/-- The diagonal entries of the `i`th transition of the standard lattice chain `a`: `π` on the
step `standardChainStep a i` and `1` elsewhere. -/
def standardChainDiag (a : Fin r → Fin h) (i : Fin r) (k : Fin h) : R :=
  if k ∈ standardChainStep a i then π else 1

@[simp]
theorem standardChainDiag_of_mem {a : Fin r → Fin h} {i : Fin r} {k : Fin h}
    (hk : k ∈ standardChainStep a i) : standardChainDiag π a i k = π :=
  ite_eq_left hk

@[simp]
theorem standardChainDiag_of_notMem {a : Fin r → Fin h} {i : Fin r} {k : Fin h}
    (hk : k ∉ standardChainStep a i) : standardChainDiag π a i k = 1 :=
  ite_eq_right hk

/-- The diagonal entries of the transitions around one period multiply to `π`. -/
theorem prod_standardChainDiag [NeZero r] {a : Fin r → Fin h} (ha : StrictMono a) :
    ∏ i, standardChainDiag π a i = fun _ ↦ π := by
  funext k
  obtain ⟨i, hi, huniq⟩ := existsUnique_mem_standardChainStep ha k
  rw [Finset.prod_apply, Finset.prod_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj ↦ ?_]
  · exact standardChainDiag_of_mem π hi
  · exact standardChainDiag_of_notMem π fun h ↦ hj (huniq j h)

variable (R) in
/-- The `i`th transition of the standard lattice chain `a`, from the lattice `Λ_{a (i+1)}` to the
lattice `Λ_{a i}` (and, for the last index, the periodicity map from `π Λ_{a 0}` to
`Λ_{a (r-1)}`), in the standard bases: the diagonal endomorphism of `R^h` with entries
`standardChainDiag π a i`. -/
noncomputable def standardChainTransition (a : Fin r → Fin h) (i : Fin r) :
    Module.End R (Fin h → R) :=
  LinearMap.mulLeft R (standardChainDiag π a i)

@[simp]
theorem standardChainTransition_apply (a : Fin r → Fin h) (i : Fin r) (x : Fin h → R)
    (k : Fin h) : standardChainTransition R π a i x k = standardChainDiag π a i k * x k := by
  simp [standardChainTransition]

/-- In the coordinates `A ⊗[R] R^h ≃ A^h`, the base change of a transition multiplies the
coordinates by the diagonal entries of the transition over `A`. -/
theorem piScalarRight_baseChange_standardChainTransition {A : Type*} [CommRing A] [Algebra R A]
    (a : Fin r → Fin h) (i : Fin r) (x : A ⊗[R] (Fin h → R)) :
    piScalarRight R A A (Fin h) ((standardChainTransition R π a i).baseChange A x) =
      standardChainDiag (algebraMap R A π) a i * piScalarRight R A A (Fin h) x := by
  rw [standardChainTransition, piScalarRight_baseChange_mulLeft]
  congr 1
  ext k
  simp [standardChainDiag, apply_ite (algebraMap R A)]

/-- **Periodicity of the chain.** The transitions around one period,
`π Λ_{a 0} ⊆ Λ_{a (r-1)} ⊆ ⋯ ⊆ Λ_{a 0}`, compose to multiplication by `π`. -/
theorem prod_ofFn_standardChainTransition [NeZero r] {a : Fin r → Fin h} (ha : StrictMono a) :
    (List.ofFn (standardChainTransition R π a)).prod = π • 1 := by
  have h := congrArg (Algebra.lmul R (Fin h → R)) (prod_standardChainDiag π ha)
  rw [← List.prod_ofFn, map_list_prod, List.map_ofFn] at h
  refine h.trans (LinearMap.ext fun x ↦ funext fun k ↦ ?_)
  simp

/-- For a chain of period one, the only transition is the periodicity map, which is
multiplication by `π`. -/
theorem standardChainTransition_eq_smul_one (a : Fin 1 → Fin h) (i : Fin 1) :
    standardChainTransition R π a i = π • 1 := by
  ext x k
  simp [standardChainDiag, standardChainStep]

variable (R) in
/-- The coordinate map from `Λ_j` to `Λ_0`: the diagonal endomorphism of `R^h` with entries `π` at
the indices `k < j` and `1` elsewhere. If `π` is a nonzerodivisor, it is the inclusion of the
standard lattice `Λ_j` in `Λ_0 = R^h`, in the standard bases. -/
noncomputable def standardLatticeInclusion (j : Fin h) : Module.End R (Fin h → R) :=
  LinearMap.mulLeft R fun k ↦ if k < j then π else 1

@[simp]
theorem standardLatticeInclusion_apply (j : Fin h) (x : Fin h → R) :
    standardLatticeInclusion R π j x = (fun k ↦ if k < j then π else 1) * x :=
  (rfl)

/-- The coordinate map from `Λ_0` to itself is the identity. -/
theorem standardLatticeInclusion_of_val_eq_zero {j : Fin h} (hj : j.val = 0) :
    standardLatticeInclusion R π j = LinearMap.id := by
  refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
  simp [standardLatticeInclusion_apply, Fin.lt_def, hj]

/-- **The transitions are compatible with the coordinate maps to `Λ_0`.** A transition that
decreases the lattice index, followed by the coordinate map from `Λ_{a i}` to `Λ_0`, is the
coordinate map from `Λ_{a (i+1)}` to `Λ_0`. For any other transition, such as the periodicity
transition, a factor `π` appears: if `π` is a nonzerodivisor, such a transition is the inclusion of
`π Λ_{a (i+1)}` in `Λ_{a i}`. -/
theorem standardLatticeInclusion_comp_standardChainTransition (a : Fin r → Fin h) (i : Fin r) :
    standardLatticeInclusion R π (a i) ∘ₗ standardChainTransition R π a i =
      (if a i < a (finRotate r i) then 1 else π) •
        standardLatticeInclusion R π (a (finRotate r i)) := by
  refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
  have hk := mem_standardChainStep_iff (a := a) (i := i) (k := k)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, standardLatticeInclusion_apply,
    standardChainTransition_apply, standardChainDiag, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  grind

variable (R) in
/-- The coordinate map from the first lattice of the next period, `π Λ_{a 0}`, to `Λ_{a i}`: the
diagonal endomorphism of `R^h` with entries `1` at the indices `k` with `a 0 ≤ k < a i` and `π`
elsewhere. If `π` is a nonzerodivisor and `a 0 ≤ a i`, as for a monotone chain, it is the inclusion
`π Λ_{a 0} ⊆ Λ_{a i}`, in the standard bases. -/
noncomputable def standardChainPeriodInclusion (a : Fin (r + 1) → Fin h) (i : Fin (r + 1)) :
    Module.End R (Fin h → R) :=
  LinearMap.mulLeft R fun k ↦ if a 0 ≤ k ∧ k < a i then 1 else π

@[simp]
theorem standardChainPeriodInclusion_apply (a : Fin (r + 1) → Fin h) (i : Fin (r + 1))
    (x : Fin h → R) :
    standardChainPeriodInclusion R π a i x = (fun k ↦ if a 0 ≤ k ∧ k < a i then 1 else π) * x :=
  (rfl)

/-- If `a 0 ≤ a i`, the coordinate map from `π Λ_{a 0}` to `Λ_{a i}`, followed by the one from
`Λ_{a i}` to `Λ_0`, is `π` times the coordinate map from `Λ_{a 0}` to `Λ_0`. -/
theorem standardLatticeInclusion_comp_standardChainPeriodInclusion {a : Fin (r + 1) → Fin h}
    {i : Fin (r + 1)} (ha : a 0 ≤ a i) :
    standardLatticeInclusion R π (a i) ∘ₗ standardChainPeriodInclusion R π a i =
      π • standardLatticeInclusion R π (a 0) := by
  refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, standardLatticeInclusion_apply,
    standardChainPeriodInclusion_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  grind

/-- If `a 0` is at most the last lattice index, as for a monotone chain, the coordinate map from
`π Λ_{a 0}` to the last lattice of the period is the periodicity transition. -/
theorem standardChainPeriodInclusion_last {a : Fin (r + 1) → Fin h} (ha : a 0 ≤ a (Fin.last r)) :
    standardChainPeriodInclusion R π a (Fin.last r) =
      standardChainTransition R π a (Fin.last r) := by
  refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
  have hk := mem_standardChainStep_last (k := k) ha
  rw [standardChainPeriodInclusion_apply, standardChainTransition_apply, standardChainDiag,
    Pi.mul_apply]
  grind

/-- If `a 0 ≤ a i < a (i+1)`, as for a strictly increasing chain, the coordinate map from
`π Λ_{a 0}` to `Λ_{a i}` is the one to `Λ_{a (i+1)}` followed by the transition. -/
theorem standardChainTransition_comp_standardChainPeriodInclusion {a : Fin (r + 1) → Fin h}
    {i : Fin r} (h₀ : a 0 ≤ a i.castSucc) (h₁ : a i.castSucc < a i.succ) :
    standardChainTransition R π a i.castSucc ∘ₗ standardChainPeriodInclusion R π a i.succ =
      standardChainPeriodInclusion R π a i.castSucc := by
  refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
  have hi : finRotate (r + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  have hk := mem_standardChainStep_iff (a := a) (i := i.castSucc) (k := k)
  rw [hi, ite_eq_left h₁] at hk
  rw [LinearMap.comp_apply, standardChainPeriodInclusion_apply, standardChainPeriodInclusion_apply,
    standardChainTransition_apply, standardChainDiag, Pi.mul_apply, Pi.mul_apply]
  grind

/-- **Compatibility with the coordinate maps from the next period.** For a strictly increasing
chain, a family of submodules `N i` of the base changes of `Λ_{a i} = R^h` that is compatible with
the transitions of the chain is compatible with the coordinate maps from `π Λ_{a 0}` to
`Λ_{a i}`. -/
theorem map_standardChainPeriodInclusion_le {A : Type*} [CommRing A] [Algebra R A]
    {a : Fin (r + 1) → Fin h} (ha : StrictMono a)
    {N : Fin (r + 1) → Submodule A (A ⊗[R] (Fin h → R))}
    (hN : ∀ i, (N (finRotate _ i)).map ((standardChainTransition R π a i).baseChange A) ≤ N i)
    (i : Fin (r + 1)) :
    (N 0).map ((standardChainPeriodInclusion R π a i).baseChange A) ≤ N i := by
  induction i using Fin.reverseInduction with
  | last =>
    simpa only [standardChainPeriodInclusion_last π (ha.monotone (Fin.zero_le _)),
      finRotate_last] using hN (Fin.last r)
  | cast i ih =>
    have hi : finRotate (r + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [← standardChainTransition_comp_standardChainPeriodInclusion π
        (ha.monotone (Fin.zero_le _)) (ha i.castSucc_lt_succ),
      LinearMap.baseChange_comp, Submodule.map_comp]
    exact (Submodule.map_mono ih).trans (by simpa only [hi] using hN i.castSucc)

variable (R) in
/-- The incidence scheme of the standard periodic lattice chain `a` and the quotient rank `q`:
the families of submodules `F_i` of the base changes of `R^h`, with finite projective quotients of
rank `q`, such that the `i`th transition maps `F_{i+1}` into `F_i`, cyclically. -/
noncomputable abbrev standardChainScheme (q : ℕ) (a : Fin r → Fin h) : Over (Spec (.of R)) :=
  transitionScheme R (Fin h → R) (fun _ ↦ q) (finRotate r) id (standardChainTransition R π a)

/-- **A chain of period one gives the Grassmannian.** For a single lattice, the incidence scheme
of the chain is the Grassmannian of `R^h` via its projection. -/
instance isIso_transitionSchemeπ_standardChainTransition (q : ℕ) (a : Fin 1 → Fin h) :
    IsIso (transitionSchemeπ R (Fin h → R) (fun _ ↦ q) (finRotate 1) id
      (standardChainTransition R π a) 0) := by
  have := isIso_transitionSchemeι_left_of_eq_smul_one R (Fin h → R) (fun _ ↦ q) (finRotate 1) id
    (standardChainTransition R π a) (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ π)
    (standardChainTransition_eq_smul_one π a)
  rw [← transitionSchemeι_comp_flagGrassmannianProductπ]
  infer_instance

/-- **The empty chain gives the base.** For a chain without lattices, the incidence scheme is
`Spec R`. -/
instance isIso_standardChainScheme_fin_zero_hom (q : ℕ) (a : Fin 0 → Fin h) :
    IsIso (standardChainScheme R π q a).hom := by
  refine Scheme.isIso_of_forall_spec_bijective _ fun A ↦
    ⟨fun f g hfg ↦ transitionScheme_hom_ext hfg finZeroElim, fun y ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  let : Algebra R A := φ.hom.toAlgebra
  let g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ standardChainScheme R π q a :=
    transitionSchemeHomEquiv.symm ⟨finZeroElim, finZeroElim⟩
  refine ⟨g.left, ?_⟩
  simp only [Over.w, Over.mk_hom, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]

end TauCeti.AlgebraicGeometry
