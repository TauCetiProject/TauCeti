/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Dual
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Basic
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Rank.One
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Duality of standard lattice-chain incidence schemes

Let `O` be a commutative ring with an element `π` that is a nonzerodivisor (in the application, a
discrete valuation ring and a uniformizer), and let `Q` be the symmetric bilinear form on
`V = O[1/π]^h` pairing `e_k` with `e_{h-1-k}` to `1`. For the standard lattices
`Λ_j = π O e₀ ⊕ ⋯ ⊕ π O e_{j-1} ⊕ O e_j ⊕ ⋯ ⊕ O e_{h-1}` of
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic` and their periodic extension
`Λ_{j+h} = π Λ_j`, the dual lattice `Λ_j^∨ = {v | Q(Λ_j, v) ⊆ O}` is `Λ_{-j}`. In the standard
basis of `Λ_j` and `π⁻¹` times the standard basis of `Λ_{h-j}` (or the standard basis of `Λ_0` for
`j = 0`), the perfect pairing `Λ_j × Λ_{-j} → O` has Gram matrix the antidiagonal permutation matrix
(`TauCeti.AlgebraicGeometry.standardChainPairing`), for every `j`.

So the dual of the standard periodic lattice chain `(Λ_{a i})ᵢ` is the chain `(Λ_{-a i})ᵢ`, read in
the opposite order. If `e` is a permutation of the indices with `e j = e (j + 1) + 1`, the chain
`j ↦ -a (e j)` lists the dual lattices in the same decreasing order as the chain,
`Λ_{-a (e 0)} ⊇ Λ_{-a (e 1)} ⊇ ⋯`
(`TauCeti.AlgebraicGeometry.isAdjointPair_standardChainTransition`), and taking orthogonals of the
summands for `Q` is an isomorphism

`standardChainScheme O π q a ≅ standardChainScheme O π l (fun j ↦ -a (e j))`

whenever `q + l = h` (`TauCeti.AlgebraicGeometry.standardChainSchemeDualIso`). Over a discrete
valuation ring this is the duality of local models of `GL_h` exchanging the minuscule cocharacters
with weight-one subspaces of ranks `l` and `q`. As in
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic`, the definitions and results are stated
for every commutative ring `O` and every `π`, in the coordinates above.

Every strictly increasing chain has a strictly increasing dual of this form
(`TauCeti.AlgebraicGeometry.exists_strictMono_neg_comp`): reverse the order of the indices, and
rotate it so that `Λ_0` stays first if it belongs to the chain. Combined with the flatness of the
incidence scheme in quotient rank one
(`TauCeti.AlgebraicGeometry.flat_standardChainScheme_one_hom`), this proves the flatness of the
incidence scheme, and the reducedness of its geometric fibres, in quotient rank `h - 1`, that is,
for weight-one subspaces of rank one. In the same way the flatness for all chains with `r` members
in one quotient rank `l` implies the flatness in quotient rank `h - l`.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardChainPairing O h`: the bilinear form
  `(x, y) ↦ ∑ k, x_k y_{h-1-k}` on `O^h`.
* `TauCeti.AlgebraicGeometry.standardChainSchemeDualIso`: the duality isomorphism of incidence
  schemes of standard lattice chains.

## Main results

* `TauCeti.AlgebraicGeometry.isAdjointPair_standardChainTransition`: the transitions of the dual
  chain are the adjoints of those of the chain.
* `TauCeti.AlgebraicGeometry.exists_strictMono_neg_comp`: a strictly increasing chain has a
  strictly increasing dual.
* `TauCeti.AlgebraicGeometry.exists_strictMono_nonempty_iso_standardChainScheme`: the incidence
  scheme in quotient rank `q` is isomorphic to one in quotient rank `h - q`.
* `TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_add_eq_of_forall`,
  `TauCeti.AlgebraicGeometry.geometricallyReduced_standardChainScheme_hom_of_add_eq_of_forall`:
  flatness and reducedness of the geometric fibres in quotient rank `l`, for all chains with `r`
  members, imply the same in quotient rank `h - l`.
* `TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_add_one_eq`: the incidence scheme is
  flat in quotient rank `h - 1`.
* `TauCeti.AlgebraicGeometry.geometricallyReduced_standardChainScheme_hom_of_add_one_eq`: its
  geometric fibres are reduced in quotient rank `h - 1`.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27 and §3.29, for the duality of lattice chains and of their models.
* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the standard lattice chains and the flatness of their models.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry Matrix

namespace TauCeti.AlgebraicGeometry

/-! ### The antidiagonal pairing -/

section Pairing

variable (R : Type u) [CommRing R] (h : ℕ)

/-- The symmetric bilinear form `(x, y) ↦ ∑ k, x_k y_{h-1-k}` on `R^h`, whose Gram matrix is the
antidiagonal permutation matrix `TauCeti.AntidiagonalSpecialOrthogonal.formMatrix`. If `π` is a
nonzerodivisor, it is the perfect pairing of the standard lattice `Λ_j` with its dual lattice
`Λ_{-j}` for the form pairing `e_k` with `e_{h-1-k}` to `1`, in the standard basis of `Λ_j` and
`π⁻¹` times the standard basis of `Λ_{h-j}`. -/
noncomputable def standardChainPairing : LinearMap.BilinForm R (Fin h → R) :=
  toBilin' (AntidiagonalSpecialOrthogonal.formMatrix R h)

variable {R h}

@[simp]
theorem standardChainPairing_apply (x y : Fin h → R) :
    standardChainPairing R h x y = ∑ k, x k * y k.rev := by
  rw [standardChainPairing, toBilin'_apply', AntidiagonalSpecialOrthogonal.formMatrix_mulVec]
  rfl

/-- The antidiagonal pairing is perfect, over every commutative ring. -/
instance isPerfPair_standardChainPairing : (standardChainPairing R h).IsPerfPair := by
  rw [standardChainPairing, isPerfPair_toBilin'_iff, isUnit_iff_isUnit_det]
  exact AntidiagonalSpecialOrthogonal.isUnit_det_formMatrix

end Pairing

variable {h r : ℕ}

/-! ### The dual chain -/

section Step

variable {a : Fin r → Fin h} {e : Equiv.Perm (Fin r)}

variable (R : Type u) [CommRing R] (π : R)

/-- **The transitions of the dual chain are the adjoint transitions.** If `e j = e (j + 1) + 1`
for all `j`, the `j`th transition of the chain `j ↦ -a (e j)` is the adjoint, for the antidiagonal
pairing, of the `e (j + 1)`th transition of the chain `a`. If `π` is a nonzerodivisor and the chain
is strictly increasing, this says that the dual of the inclusion `Λ_{a (i+1)} ⊆ Λ_{a i}` is the
inclusion `Λ_{-a i} ⊆ Λ_{-a (i+1)}` of the dual lattices. -/
theorem isAdjointPair_standardChainTransition (he : ∀ j, e j = finRotate r (e (finRotate r j)))
    (j : Fin r) :
    LinearMap.IsAdjointPair (standardChainPairing R h) (standardChainPairing R h)
      (standardChainTransition R π a (e (finRotate r j)))
      (standardChainTransition R π (fun j ↦ -a (e j)) j) := by
  intro x y
  simp only [standardChainPairing_apply, standardChainTransition_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : standardChainDiag π (fun j ↦ -a (e j)) j k.rev =
      standardChainDiag π a (e (finRotate r j)) k := by
    by_cases hmem : k ∈ standardChainStep a (e (finRotate r j))
    · rw [standardChainDiag_of_mem π hmem, standardChainDiag_of_mem π
        ((rev_mem_standardChainStep_iff he j k.rev).1 (by rwa [Fin.rev_rev]))]
    · rw [standardChainDiag_of_notMem π hmem, standardChainDiag_of_notMem π
        fun h ↦ hmem (by simpa using (rev_mem_standardChainStep_iff he j k.rev).2 h)]
  rw [hk]
  ring

end Step

/-! ### The duality isomorphism -/

variable (R : Type u) [CommRing R] (π : R) {a : Fin r → Fin h}

/-- **Duality of lattice-chain incidence schemes.** Let `e` be a permutation of the indices with
`e j = e (j + 1) + 1`, so that the chain `j ↦ -a (e j)` lists the duals of the lattices of the
chain `a`, and let `q + l = h`. Taking orthogonals for the antidiagonal pairing,
`(F_i)ᵢ ↦ (F_{e j}^⊥)ⱼ`, is an isomorphism from the incidence scheme of the chain `a` in quotient
rank `q` to the incidence scheme of the chain `j ↦ -a (e j)` in quotient rank `l`. -/
noncomputable def standardChainSchemeDualIso (e : Equiv.Perm (Fin r))
    (he : ∀ j, e j = finRotate r (e (finRotate r j))) {q l : ℕ} (hql : q + l = h) :
    standardChainScheme R π q a ≅ standardChainScheme R π l (fun j ↦ -a (e j)) :=
  transitionSchemeDualIso (standardChainPairing R h) (Module.rankAtStalk_fin_fun h) e
    (fun _ ↦ hql) ((finRotate r).trans e) (fun _ ↦ rfl) he
    (isAdjointPair_standardChainTransition R π he)

/-- The forward map of `standardChainSchemeDualIso` is the duality morphism of transition schemes
for the antidiagonal pairing: it sends `(F_i)ᵢ` to `(F_{e j}^⊥)ⱼ`. -/
@[simp]
theorem standardChainSchemeDualIso_hom (e : Equiv.Perm (Fin r))
    (he : ∀ j, e j = finRotate r (e (finRotate r j))) {q l : ℕ} (hql : q + l = h) :
    (standardChainSchemeDualIso R π (a := a) e he hql).hom =
      (transitionSchemeDualHom (standardChainPairing R h) (Module.rankAtStalk_fin_fun h) e
        (fun _ ↦ hql) ((finRotate r).trans e) (fun _ ↦ rfl) he
        (isAdjointPair_standardChainTransition R π he) :
          standardChainScheme R π q a ⟶ standardChainScheme R π l fun j ↦ -a (e j)) :=
  transitionSchemeDualIso_hom _ _ _ _ _ _

/-! ### Strictly increasing duals -/

/-- The values of a strictly increasing chain after its first index, or all of them if the first
one is nonzero, are nonzero, so their negatives are `h` minus them. -/
private theorem val_neg_apply_of_strictMono {m : ℕ} {a : Fin (m + 1) → Fin h} (ha : StrictMono a)
    (u : Fin (m + 1)) (hu : (a 0).val ≠ 0 ∨ u ≠ 0) : (-a u).val = h - (a u).val := by
  have hpos : (a u).val ≠ 0 := by
    rcases hu with hu | hu
    · have := ha.monotone (Fin.zero_le u)
      rw [Fin.le_def] at this
      omega
    · have := ha (Fin.pos_iff_ne_zero.2 hu)
      rw [Fin.lt_def] at this
      omega
  have : NeZero h := .of_pos (a u).pos
  simp [Fin.val_neg, Fin.ext_iff, hpos]

/-- If `Λ_0` belongs to a strictly increasing chain, negating the indices gives a strictly
increasing dual chain. -/
private theorem strictMono_neg_comp_neg {m : ℕ} {a : Fin (m + 1) → Fin h} (ha : StrictMono a)
    (h₀ : (a 0).val = 0) : StrictMono fun j ↦ -a (-j) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
  have hsucc : -i.succ ≠ 0 := neg_ne_zero.2 (Fin.succ_ne_zero i)
  simp only [Fin.lt_def]
  rw [val_neg_apply_of_strictMono ha _ (Or.inr hsucc)]
  by_cases hi : i.val = 0
  · have h0 : -i.castSucc = 0 := neg_eq_zero.2 (Fin.ext hi)
    have h0' : (-a 0).val = 0 := by
      have : NeZero h := .of_pos (a 0).pos
      simp [Fin.val_neg, Fin.ext_iff, h₀]
    rw [h0, h0']
    have := (a (-i.succ)).isLt
    omega
  · have hcast : -i.castSucc ≠ 0 :=
      neg_ne_zero.2 fun h ↦ hi (by simpa using congrArg Fin.val h)
    have hlt : a (-i.succ) < a (-i.castSucc) := ha <| by
      simp only [Fin.lt_def, Fin.val_neg, Fin.ext_iff, Fin.val_zero, Fin.val_succ,
        Fin.val_castSucc]
      split_ifs <;> omega
    rw [val_neg_apply_of_strictMono ha _ (Or.inr hcast)]
    rw [Fin.lt_def] at hlt
    have := (a (-i.castSucc)).isLt
    omega

/-- If `Λ_0` does not belong to a strictly increasing chain, reversing the indices gives a strictly
increasing dual chain. -/
private theorem strictMono_neg_comp_rev {m : ℕ} {a : Fin (m + 1) → Fin h} (ha : StrictMono a)
    (h₀ : (a 0).val ≠ 0) : StrictMono fun j : Fin (m + 1) ↦ -a j.rev := fun u v huv ↦ by
  have hlt : a v.rev < a u.rev := ha (Fin.rev_lt_rev.2 huv)
  simp only [Fin.lt_def]
  rw [val_neg_apply_of_strictMono ha _ (Or.inl h₀), val_neg_apply_of_strictMono ha _ (Or.inl h₀)]
  rw [Fin.lt_def] at hlt
  have := (a u.rev).isLt
  omega

/-- **A strictly increasing chain has a strictly increasing dual.** For a strictly increasing
chain `a`, some permutation `e` of the indices with `e j = e (j + 1) + 1` makes the dual chain
`j ↦ -a (e j)` strictly increasing: `e j = -j` if `a 0 = 0`, and `e j = r - 1 - j` otherwise. -/
theorem exists_strictMono_neg_comp (ha : StrictMono a) :
    ∃ e : Equiv.Perm (Fin r), (∀ j, e j = finRotate r (e (finRotate r j))) ∧
      StrictMono fun j ↦ -a (e j) := by
  rcases r with _ | m
  · exact ⟨1, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  by_cases h₀ : (a 0).val = 0
  · refine ⟨Equiv.neg _, fun j ↦ ?_, strictMono_neg_comp_neg ha h₀⟩
    simp only [Equiv.neg_apply, finRotate_apply]
    abel
  · exact ⟨Fin.revPerm, fun j ↦ by
      simp only [Fin.revPerm_apply, finRotate_apply, Fin.rev_add, sub_add_cancel],
      strictMono_neg_comp_rev ha h₀⟩

variable {R π}

/-- **The dual of a strictly increasing chain.** The incidence scheme of a strictly increasing
standard lattice chain in `R^h` in quotient rank `q` is isomorphic to that of a strictly increasing
standard lattice chain with as many members in quotient rank `h - q`. -/
theorem exists_strictMono_nonempty_iso_standardChainScheme (ha : StrictMono a) {q l : ℕ}
    (hql : q + l = h) : ∃ a' : Fin r → Fin h, StrictMono a' ∧
      Nonempty (standardChainScheme R π q a ≅ standardChainScheme R π l a') := by
  obtain ⟨e, he, ha'⟩ := exists_strictMono_neg_comp ha
  exact ⟨_, ha', ⟨standardChainSchemeDualIso R π e he hql⟩⟩

/-- If the incidence schemes of all strictly increasing chains with `r` members are flat in quotient
rank `l`, then so are those in quotient rank `h - l`. -/
theorem flat_standardChainScheme_hom_of_add_eq_of_forall (ha : StrictMono a) {q l : ℕ}
    (hql : q + l = h)
    (H : ∀ a' : Fin r → Fin h, StrictMono a' → Flat (standardChainScheme R π l a').hom) :
    Flat (standardChainScheme R π q a).hom := by
  obtain ⟨a', ha', ⟨e⟩⟩ :=
    exists_strictMono_nonempty_iso_standardChainScheme (R := R) (π := π) ha hql
  have := H a' ha'
  rw [← Over.w e.hom]
  infer_instance

/-- If the incidence schemes of all strictly increasing chains with `r` members have reduced
geometric fibres in quotient rank `l`, then so do those in quotient rank `h - l`. -/
theorem geometricallyReduced_standardChainScheme_hom_of_add_eq_of_forall (ha : StrictMono a)
    {q l : ℕ} (hql : q + l = h) (H : ∀ a' : Fin r → Fin h, StrictMono a' →
      GeometricallyReduced (standardChainScheme R π l a').hom) :
    GeometricallyReduced (standardChainScheme R π q a).hom := by
  obtain ⟨a', ha', ⟨e⟩⟩ :=
    exists_strictMono_nonempty_iso_standardChainScheme (R := R) (π := π) ha hql
  rw [← Over.w e.hom]
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyReduced.{u})
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyReduced _ _).2 (H a' ha')

/-! ### Flatness in quotient rank `h - 1` -/

/-- **Flatness in quotient rank `h - 1`.** The incidence scheme of a strictly increasing standard
lattice chain in `R^h` in quotient rank `h - 1`, that is, for weight-one subspaces of rank one, is
flat over the base, for every commutative ring `R` and every `π`. It is isomorphic to the incidence
scheme of the dual chain in quotient rank one. -/
theorem flat_standardChainScheme_hom_of_add_one_eq (ha : StrictMono a) {q : ℕ} (hq : q + 1 = h) :
    Flat (standardChainScheme R π q a).hom :=
  flat_standardChainScheme_hom_of_add_eq_of_forall ha hq fun _ ↦ flat_standardChainScheme_one_hom π

/-- The geometric fibres of the incidence scheme of a strictly increasing standard lattice chain in
`R^h` in quotient rank `h - 1` are reduced. In particular, over a discrete valuation ring its
geometric special fibre is reduced. -/
theorem geometricallyReduced_standardChainScheme_hom_of_add_one_eq (ha : StrictMono a) {q : ℕ}
    (hq : q + 1 = h) : GeometricallyReduced (standardChainScheme R π q a).hom :=
  geometricallyReduced_standardChainScheme_hom_of_add_eq_of_forall ha hq fun _ ↦
    geometricallyReduced_standardChainScheme_one_hom π

end TauCeti.AlgebraicGeometry
