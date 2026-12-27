/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Pi
public import TauCeti.Algebra.Homology.Contraction.Perturbation.Triangular
public import TauCeti.Algebra.Homology.Hypercube.Hom
import Mathlib.Data.Finset.Grade
import TauCeti.Algebra.Module.LinearMap.BigOperators
import TauCeti.Data.Finset.Card

/-!
# Transferring a hypercube of chain complexes along contractions of its vertices

Let `H` be a hypercube of chain complexes with modules `C S` at the vertices and arrows
`D_{S,T}`, and let every vertex complex `(C S, D_{S,S})` be contracted onto a complex
`(N S, dN S)` by a special contraction `c S`, with inclusion `i_S`, projection `p_S` and homotopy
`h_S`, so that `p_S i_S = 1` and `D_{S,S} h_S + h_S D_{S,S} = 1 - i_S p_S`. Homological
perturbation transfers the whole hypercube to the contracted vertices: the arrows between distinct
vertices are a perturbation of the direct sum of the vertex complexes which is strictly triangular
for the order of the cube, so the perturbation series is a finite sum over strictly increasing
paths of the cube. This is how surgery hypercubes are replaced by hypercubes on smaller complexes
in the comparison of Heegaard Floer homology with lattice homology.

The perturbation operator `X = (1 + δ h)⁻¹ δ` of the arrows `δ` between distinct vertices has the
components `X_{S,T}` (`TauCeti.ChainHypercube.transferSeries`), determined by the recursion

`X_{S,T} = D_{S,T} - ∑_{S ⊂ U ⊂ T} D_{U,T} h_U X_{S,U}` for `S ≠ T`

(`TauCeti.ChainHypercube.transferSeries_eq_sub_sum`), with `X_{S,T} = 0` unless `S ⊂ T`, and by
its mirror image `X_{S,T} = D_{S,T} - ∑_{S ⊂ U ⊂ T} X_{U,T} h_U D_{S,U}`
(`TauCeti.ChainHypercube.transferSeries_eq_sub_sum_comp`). Unrolled, `X_{S,T}` is the sum over the
strictly increasing paths `S = U₀ ⊂ U₁ ⊂ ⋯ ⊂ U_m = T` of the signed composites
`(-1)^(m-1) D_{U_{m-1},U_m} h ⋯ h D_{U₀,U₁}` (`TauCeti.ChainHypercube.chainComp`,
`TauCeti.ChainHypercube.transferSeries_eq_sum_chainComp`). Along an edge `S ⋖ T` there is no
intermediate vertex and `X_{S,T} = D_{S,T}` (`TauCeti.ChainHypercube.transferSeries_of_covBy`); on a
square face it is `D_{S,T} - ∑_U D_{U,T} h_U D_{S,U}`
(`TauCeti.ChainHypercube.transferSeries_of_card_sdiff_eq_two`).

The paths of length at least two are the higher terms of the transferred arrows. They all vanish,
leaving `p_T D_{S,T} i_S` as along an edge, as soon as `p_T D_{U,T} h_U = 0` for every intermediate
vertex `U` (`TauCeti.ChainHypercube.arrow_transfer_eq_of_proj_comp_arrow_comp_homotopy_eq_zero`), or
`h_U D_{S,U} i_S = 0` for every intermediate vertex `U`
(`TauCeti.ChainHypercube.arrow_transfer_eq_of_homotopy_comp_arrow_comp_incl_eq_zero`).

The transferred hypercube `TauCeti.ChainHypercube.transfer` has the vertex complexes `(N S, dN S)`
and the arrows `p_T X_{S,T} i_S` between distinct vertices
(`TauCeti.ChainHypercube.arrow_transfer_of_ne`); along an edge this is `p_T D_{S,T} i_S`. Its total
complex is a special deformation retract of the total complex of `H`
(`TauCeti.ChainHypercube.transferContraction`), with the perturbed inclusion `i - h X i`,
projection `p - p X h` and homotopy `h - h X h`. These are maps and a homotopy of hypercubes
(`TauCeti.ChainHypercube.transferIncl`, `TauCeti.ChainHypercube.transferProj`,
`TauCeti.ChainHypercube.transferHomotopy`), so the transferred hypercube is homotopy equivalent to
`H` as a hypercube, not only through its total complex: the projection after the inclusion is the
identity, and the inclusion after the projection is homotopic to the identity through a homotopy
of hypercubes.

The contracting equation is oriented as in `TauCeti.LinearSpecialContraction`, with
`1 - i p` on the right, so the homotopies are the negatives of those of the convention
`i p - 1 = D h + h D`.

## Main definitions

* `TauCeti.ChainHypercube.transferSeries`: the components `X_{S,T}` of the perturbation operator
  of the arrows between distinct vertices.
* `TauCeti.ChainHypercube.chainComp`: the signed composite of the arrows and homotopies along a
  strictly increasing path.
* `TauCeti.ChainHypercube.transfer`: the hypercube transferred to the contracted vertices.
* `TauCeti.ChainHypercube.transferContraction`: the special contraction of the total complex of
  `H` onto that of the transferred hypercube.
* `TauCeti.ChainHypercube.transferIncl`, `TauCeti.ChainHypercube.transferProj`,
  `TauCeti.ChainHypercube.transferHomotopy`: its inclusion, projection and homotopy as maps and a
  homotopy of hypercubes.

## Main results

* `TauCeti.ChainHypercube.transferSeries_eq_sub_sum`,
  `TauCeti.ChainHypercube.transferSeries_eq_sub_sum_comp`: the recursions along strictly
  increasing paths.
* `TauCeti.ChainHypercube.transferSeries_eq_sum_chainComp`: the components `X_{S,T}` as finite
  sums over the strictly increasing paths from `S` to `T`.
* `TauCeti.ChainHypercube.arrow_transfer_eq_of_proj_comp_arrow_comp_homotopy_eq_zero`,
  `TauCeti.ChainHypercube.arrow_transfer_eq_of_homotopy_comp_arrow_comp_incl_eq_zero`: criteria
  for the higher terms of a transferred arrow to vanish.
* `TauCeti.ChainHypercube.arrow_transfer_self`, `TauCeti.ChainHypercube.arrow_transfer_of_ne`,
  `TauCeti.ChainHypercube.arrow_transfer_of_covBy`: the arrows of the transferred hypercube.
* `TauCeti.ChainHypercube.transferProj_comp_transferIncl`: the projection after the inclusion is
  the identity of the transferred hypercube.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes of chain complexes and homological perturbation).
* V. K. A. M. Gugenheim, L. A. Lambe, and J. D. Stasheff, *Perturbation theory in differential
  homological algebra II*, Illinois Journal of Mathematics 35 (1991), 357--373.
-/

public section

open Finset

namespace TauCeti.ChainHypercube

variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
  {C N : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (N S)] [∀ S, Module R (N S)]
  (H : ChainHypercube R C) {dN : ∀ S, Module.End R (N S)}
  (c : ∀ S, LinearSpecialContraction (H.arrow S S) (dN S))

/-! ### The perturbation by the arrows between distinct vertices -/

omit [DecidableEq ι] in
/-- Adding the arrows between distinct vertices to the vertex differentials gives the total
differential. -/
private theorem piMap_add_total_sub_vertexDifferential :
    LinearMap.piMap (fun S ↦ H.arrow S S) + (H.total - H.vertexDifferential) = H.total := by
  rw [← vertexDifferential_def, add_sub_cancel]

omit [DecidableEq ι] in
/-- The arrows between distinct vertices are a perturbation of the vertex differentials. -/
private theorem perturbation_sq :
    (LinearMap.piMap (fun S ↦ H.arrow S S) + (H.total - H.vertexDifferential)) ∘ₗ
        (LinearMap.piMap (fun S ↦ H.arrow S S) + (H.total - H.vertexDifferential)) =
      LinearMap.piMap (fun S ↦ H.arrow S S) ∘ₗ LinearMap.piMap (fun S ↦ H.arrow S S) := by
  rw [piMap_add_total_sub_vertexDifferential, total_comp_total, ← vertexDifferential_def,
    vertexDifferential_comp_vertexDifferential]

omit [DecidableEq ι] in
/-- The arrows between distinct vertices of `H` composed with the homotopy of the product of the
vertex contractions are strictly triangular, so `1 + δ h` is invertible. -/
private theorem isUnit_one_add_mul_pi_homotopy :
    IsUnit (1 + (H.total - H.vertexDifferential) * (LinearSpecialContraction.pi c).homotopy) := by
  classical
  exact (LinearSpecialContraction.pi c).isUnit_one_add_mul_homotopy_of_isStrictlyTriangular _
    (LinearMap.completeOrthogonalIdempotents_single_comp_proj R C)
    (LinearSpecialContraction.commute_single_comp_proj_pi_homotopy c)
    H.isStrictlyTriangular_total_sub_vertexDifferential

/-! ### The components of the perturbation operator -/

/-- The component `X_{S,T} : C S → C T` of the perturbation operator `X = (1 + δ h)⁻¹ δ`, where `δ`
is the sum of the arrows of `H` between distinct vertices and `h` is the direct sum of the
homotopies of the vertex contractions. It is the sum over the strictly increasing chains
`S = U₀ ⊂ ⋯ ⊂ U_m = T` of `(-1)^(m-1) D_{U_{m-1},U_m} h ⋯ h D_{U₀,U₁}`
(`TauCeti.ChainHypercube.transferSeries_eq_sum_chainComp`). -/
noncomputable def transferSeries (S T : Finset ι) : C S →ₗ[R] C T :=
  LinearMap.proj T ∘ₗ (LinearSpecialContraction.pi c).perturbationSeries
    (H.total - H.vertexDifferential) ∘ₗ LinearMap.single R C S

/-- The component `X_{S,T}` is the component from `S` to `T` of the perturbation operator. -/
theorem transferSeries_def (S T : Finset ι) :
    H.transferSeries c S T = LinearMap.proj T ∘ₗ (LinearSpecialContraction.pi c).perturbationSeries
      (H.total - H.vertexDifferential) ∘ₗ LinearMap.single R C S :=
  (rfl)

/-- The component `X_{S,T}` vanishes unless `S ⊂ T`. -/
theorem transferSeries_eq_zero_of_not_ssubset {S T : Finset ι} (h : ¬S ⊂ T) :
    H.transferSeries c S T = 0 :=
  (LinearMap.single_comp_proj_mul_mul_single_comp_proj_eq_zero_iff R C _ S T).1
    ((LinearSpecialContraction.pi c).isStrictlyTriangular_perturbationSeries _
      (LinearMap.completeOrthogonalIdempotents_single_comp_proj R C)
      (LinearSpecialContraction.commute_single_comp_proj_pi_homotopy c)
      H.isStrictlyTriangular_total_sub_vertexDifferential |>.mul_mul_eq_zero h)

/-- The component `X_{S,S}` at a vertex vanishes. -/
@[simp]
theorem transferSeries_self (S : Finset ι) : H.transferSeries c S S = 0 :=
  H.transferSeries_eq_zero_of_not_ssubset c (ssubset_irrefl S)

/-- A recursion in the ring of endomorphisms of `Π U, C U`, read off at the coordinates. If the
component from `S` to `T` of `Y` is that of `δ` minus a sum of products `A_{T,U} h_U B_{U,S}` of
components, then the component `C S → C T` of `Y` is `D_{S,T}` minus the sum of the composites of
the components of `A` and `B` through `h_U`. -/
private theorem proj_comp_comp_single_eq_sub_sum {S T : Finset ι} (h : S ≠ T)
    (s : Finset (Finset ι)) (Y : Module.End R ((U : Finset ι) → C U))
    (A B : Finset ι → Module.End R ((U : Finset ι) → C U))
    (hY : (LinearMap.single R C T ∘ₗ LinearMap.proj T) * Y *
        (LinearMap.single R C S ∘ₗ LinearMap.proj S) =
      (LinearMap.single R C T ∘ₗ LinearMap.proj T) * (H.total - H.vertexDifferential) *
          (LinearMap.single R C S ∘ₗ LinearMap.proj S) -
        ∑ U ∈ s, (LinearMap.single R C T ∘ₗ LinearMap.proj T) * A U *
          (LinearMap.single R C U ∘ₗ LinearMap.proj U) * (LinearSpecialContraction.pi c).homotopy *
            ((LinearMap.single R C U ∘ₗ LinearMap.proj U) * B U *
              (LinearMap.single R C S ∘ₗ LinearMap.proj S))) :
    LinearMap.proj T ∘ₗ Y ∘ₗ LinearMap.single R C S =
      H.arrow S T - ∑ U ∈ s, (LinearMap.proj T ∘ₗ A U ∘ₗ LinearMap.single R C U) ∘ₗ
        (c U).homotopy ∘ₗ LinearMap.proj U ∘ₗ B U ∘ₗ LinearMap.single R C S := by
  have key := congr(LinearMap.proj T ∘ₗ $hY ∘ₗ LinearMap.single R C S)
  have hps (U : Finset ι) (g : C S →ₗ[R] C U) :
      LinearMap.proj U ∘ₗ LinearMap.single R C U ∘ₗ g = g := by
    rw [← LinearMap.comp_assoc, LinearMap.proj_comp_single_same, LinearMap.id_comp]
  rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.finsetSum_comp,
    LinearMap.comp_finsetSum] at key
  simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc, hps, LinearMap.proj_comp_single_same,
    LinearMap.comp_id] at key
  rw [key, H.proj_comp_total_sub_vertexDifferential_comp_single_of_ne h]
  refine congrArg _ (sum_congr rfl fun U _ ↦ ?_)
  rw [← LinearMap.proj_comp_piMap_comp_single_same (fun U ↦ (c U).homotopy) U,
    ← LinearSpecialContraction.pi_homotopy]
  simp only [LinearMap.comp_assoc]

/-- **The transfer recursion along strictly increasing paths.** Between distinct vertices,
`X_{S,T} = D_{S,T} - ∑_{S ⊂ U ⊂ T} D_{U,T} h_U X_{S,U}`. -/
theorem transferSeries_eq_sub_sum {S T : Finset ι} (h : S ≠ T) :
    H.transferSeries c S T =
      H.arrow S T - ∑ U ∈ Ioo S T, H.arrow U T ∘ₗ (c U).homotopy ∘ₗ H.transferSeries c S U := by
  -- The recursion for strictly triangular perturbations, read off at the coordinates.
  rw [transferSeries_def, H.proj_comp_comp_single_eq_sub_sum c h _ _ _ _
    ((LinearSpecialContraction.pi c).mul_perturbationSeries_mul_eq_sub_sum
      (H.total - H.vertexDifferential)
      (LinearMap.completeOrthogonalIdempotents_single_comp_proj R C)
      (LinearSpecialContraction.commute_single_comp_proj_pi_homotopy c)
      H.isStrictlyTriangular_total_sub_vertexDifferential S T)]
  refine congrArg _ (sum_congr rfl fun U hU ↦ ?_)
  rw [H.proj_comp_total_sub_vertexDifferential_comp_single_of_ne (mem_Ioo.1 hU).2.ne,
    transferSeries_def]

/-- Along an edge `S ⋖ T` of the cube there is no intermediate vertex, and `X_{S,T} = D_{S,T}`. -/
theorem transferSeries_of_covBy {S T : Finset ι} (h : S ⋖ T) :
    H.transferSeries c S T = H.arrow S T := by
  rw [H.transferSeries_eq_sub_sum c h.ne,
    sum_eq_zero fun U hU ↦ (h.2 (mem_Ioo.1 hU).1 (mem_Ioo.1 hU).2).elim, sub_zero]

/-- **The transfer recursion along strictly increasing paths, from the source.** Between distinct
vertices, `X_{S,T} = D_{S,T} - ∑_{S ⊂ U ⊂ T} X_{U,T} h_U D_{S,U}`. -/
theorem transferSeries_eq_sub_sum_comp {S T : Finset ι} (h : S ≠ T) :
    H.transferSeries c S T =
      H.arrow S T - ∑ U ∈ Ioo S T, H.transferSeries c U T ∘ₗ (c U).homotopy ∘ₗ H.arrow S U := by
  -- The mirrored recursion for strictly triangular perturbations, read off at the coordinates.
  rw [transferSeries_def, H.proj_comp_comp_single_eq_sub_sum c h _ _ _ _
    ((LinearSpecialContraction.pi c).mul_perturbationSeries_mul_eq_sub_sum_mul
      (H.total - H.vertexDifferential)
      (LinearMap.completeOrthogonalIdempotents_single_comp_proj R C)
      (LinearSpecialContraction.commute_single_comp_proj_pi_homotopy c)
      H.isStrictlyTriangular_total_sub_vertexDifferential S T)]
  refine congrArg _ (sum_congr rfl fun U hU ↦ ?_)
  rw [H.proj_comp_total_sub_vertexDifferential_comp_single_of_ne (mem_Ioo.1 hU).1.ne,
    transferSeries_def]

/-- On a square face of the cube, where `T` has exactly two more elements than `S`, the component
`X_{S,T}` is `D_{S,T} - ∑ D_{U,T} h_U D_{S,U}`, the sum running over the two intermediate vertices
`U`: the paths through the face have length at most two. If `T \ S` has two elements and `S` is not
contained in `T`, there are no intermediate vertices and both sides are zero. -/
theorem transferSeries_of_card_sdiff_eq_two {S T : Finset ι} (h2 : #(T \ S) = 2) :
    H.transferSeries c S T =
      H.arrow S T - ∑ U ∈ Ioo S T, H.arrow U T ∘ₗ (c U).homotopy ∘ₗ H.arrow S U := by
  have hne : S ≠ T := by
    rintro rfl
    simp at h2
  rw [H.transferSeries_eq_sub_sum c hne]
  refine congrArg _ (sum_congr rfl fun U hU ↦ ?_)
  obtain ⟨hSU, hUT⟩ := mem_Ioo.1 hU
  have hcov : S ⋖ U := by
    refine Finset.covBy_iff_card_sdiff_eq_one.2 ⟨hSU.subset, ?_⟩
    have h₁ := card_sdiff_lt_card_sdiff_of_ssubset_right hSU.subset hUT
    have h₂ := card_pos.2 (sdiff_nonempty.2 (not_le_of_gt hSU))
    omega
  rw [H.transferSeries_of_covBy c hcov]

/-! ### The transfer as a sum over strictly increasing paths -/

/-- The **signed composite along a path of the cube.** For the list `[U₁, …, U_{m-1}]` of the
intermediate vertices of a path `S = U₀ ⊂ U₁ ⊂ ⋯ ⊂ U_m = T`, this is

`(-1)^(m-1) D_{U_{m-1},T} h_{U_{m-1}} ⋯ h_{U₂} D_{U₁,U₂} h_{U₁} D_{S,U₁} : C S → C T`.

With no intermediate vertex it is the arrow `D_{S,T}`. These are the terms of the component
`X_{S,T}` (`TauCeti.ChainHypercube.transferSeries_eq_sum_chainComp`). -/
def chainComp : List (Finset ι) → (S T : Finset ι) → C S →ₗ[R] C T
  | [], S, T => H.arrow S T
  | U :: l, S, T => -(chainComp l U T ∘ₗ (c U).homotopy ∘ₗ H.arrow S U)

omit [DecidableEq ι] in
/-- Along a path with no intermediate vertex, the composite is the arrow `D_{S,T}`. -/
@[simp]
theorem chainComp_nil (S T : Finset ι) : H.chainComp c [] S T = H.arrow S T := by
  simp [chainComp]

omit [DecidableEq ι] in
/-- A path through the intermediate vertices `U, …` is its first step `D_{S,U}` followed, through
`h_U` and with a change of sign, by the rest of the path. -/
@[simp]
theorem chainComp_cons (U : Finset ι) (l : List (Finset ι)) (S T : Finset ι) :
    H.chainComp c (U :: l) S T = -(H.chainComp c l U T ∘ₗ (c U).homotopy ∘ₗ H.arrow S U) := by
  simp [chainComp]

/-- The component from `S` to `T` of the signed product of the perturbation along a path from `S`
to `T` is the signed composite of the arrows and homotopies along it. -/
private theorem proj_comp_chainProduct_comp_single :
    ∀ (l : List (Finset ι)) {S T : Finset ι}, l.IsChain (· < ·) → l.head? = some S →
      l.getLast? = some T → 2 ≤ l.length →
      LinearMap.proj T ∘ₗ chainProduct (fun U ↦ LinearMap.single R C U ∘ₗ LinearMap.proj U)
          (H.total - H.vertexDifferential) (LinearSpecialContraction.pi c).homotopy l ∘ₗ
            LinearMap.single R C S =
        H.chainComp c l.tail.dropLast S T
  | [], _, _, _, _, _, hl => by simp at hl
  | [_], _, _, _, _, _, hl => by simp at hl
  | [U, V], S, T, hl, hS, hT, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hS hT
    subst hS hT
    have hUV : U ≠ V := (List.isChain_cons_cons.1 hl).1.ne
    simp only [chainProduct_pair, List.tail_cons, List.dropLast_singleton, chainComp_nil,
      Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.proj_comp_single_same,
      LinearMap.comp_id]
    rw [← LinearMap.comp_assoc, LinearMap.proj_comp_single_same, LinearMap.id_comp,
      H.proj_comp_total_sub_vertexDifferential_comp_single_of_ne hUV]
  | W :: U :: V :: l, S, T, hl, hS, hT, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hS
    subst hS
    obtain ⟨hWU, hl'⟩ := List.isChain_cons_cons.1 hl
    have ih := proj_comp_chainProduct_comp_single (U :: V :: l) hl' rfl
      (by simpa only [List.getLast?_cons_cons] using hT) (by simp)
    have hhU (g : C W →ₗ[R] C U) :
        (LinearSpecialContraction.pi c).homotopy ∘ₗ LinearMap.single R C U ∘ₗ g =
          LinearMap.single R C U ∘ₗ (c U).homotopy ∘ₗ g := by
      rw [← LinearMap.comp_assoc, LinearSpecialContraction.pi_homotopy,
        LinearMap.piMap_comp_single, LinearMap.comp_assoc]
    simp only [List.tail_cons] at ih
    simp only [chainProduct_cons_cons_cons, List.tail_cons, List.dropLast_cons_cons, chainComp_cons,
      Module.End.mul_eq_comp, LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_assoc,
      LinearMap.proj_comp_single_same, LinearMap.comp_id, hhU]
    rw [← H.proj_comp_total_sub_vertexDifferential_comp_single_of_ne hWU.ne, ← ih]
    simp only [LinearMap.comp_assoc]

/-- **The transfer as a sum over strictly increasing paths.** The component `X_{S,T}` of the
perturbation operator is the sum, over the strictly increasing paths `S = U₀ ⊂ U₁ ⊂ ⋯ ⊂ U_m = T`
of the cube with at least one step, of the signed composites

`(-1)^(m-1) D_{U_{m-1},T} h_{U_{m-1}} ⋯ h_{U₁} D_{S,U₁}`

(`TauCeti.ChainHypercube.chainComp`), whose intermediate vertices `U₁, …, U_{m-1}` are the entries
of the series `p` other than its first and last. So the arrows `p_T X_{S,T} i_S` of the transferred
hypercube (`TauCeti.ChainHypercube.arrow_transfer_of_ne`) are finite sums over the strictly
increasing paths from `S` to `T`. -/
theorem transferSeries_eq_sum_chainComp (S T : Finset ι) :
    H.transferSeries c S T =
      ∑ p : LTSeries (Finset ι) with p.head = S ∧ p.last = T ∧ p.length ≠ 0,
        H.chainComp c p.toList.tail.dropLast S T := by
  set e : Finset ι → Module.End R ((U : Finset ι) → C U) :=
    fun U ↦ LinearMap.single R C U ∘ₗ LinearMap.proj U
  have hX : H.transferSeries c S T = LinearMap.proj T ∘ₗ
      (e T * (LinearSpecialContraction.pi c).perturbationSeries (H.total - H.vertexDifferential) *
        e S) ∘ₗ LinearMap.single R C S := by
    simp only [e, transferSeries_def, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      LinearMap.proj_comp_single_same, LinearMap.comp_id]
    simp only [← LinearMap.comp_assoc, LinearMap.proj_comp_single_same, LinearMap.id_comp]
  rw [hX, (LinearSpecialContraction.pi c).mul_perturbationSeries_mul_eq_sum_chainProduct
    (H.total - H.vertexDifferential)
    (LinearMap.completeOrthogonalIdempotents_single_comp_proj R C)
    (LinearSpecialContraction.commute_single_comp_proj_pi_homotopy c)
    H.isStrictlyTriangular_total_sub_vertexDifferential S T]
  -- The series of length zero contribute nothing.
  have h0 (p : LTSeries (Finset ι)) (h0 : p.length = 0) :
      LinearMap.proj T ∘ₗ chainProduct (fun U ↦ LinearMap.single R C U ∘ₗ LinearMap.proj U)
        (H.total - H.vertexDifferential) (LinearSpecialContraction.pi c).homotopy p.toList ∘ₗ
          LinearMap.single R C S = 0 := by
    rw [RelSeries.eq_singleton_last p h0, RelSeries.toList_singleton, chainProduct_singleton,
      LinearMap.zero_comp, LinearMap.comp_zero]
  rw [LinearMap.finsetSum_comp, LinearMap.comp_finsetSum,
    ← sum_filter_of_ne (p := fun p : LTSeries (Finset ι) ↦ p.length ≠ 0)
      fun p _ hp hp0 ↦ hp (h0 p hp0), filter_filter]
  simp only [and_assoc]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hS, hT, h0⟩ := (mem_filter.1 hp).2
  refine H.proj_comp_chainProduct_comp_single c p.toList p.isChain_toList ?_ ?_ ?_
  · rw [List.head?_eq_some_head p.toList_ne_nil, RelSeries.head_toList, hS]
  · rw [List.getLast?_eq_some_getLast p.toList_ne_nil, RelSeries.getLast_toList, hT]
  · rw [RelSeries.length_toList]
    omega

/-! ### Components of coordinatewise maps around the perturbation operator -/

section Components

variable {P Q : Finset ι → Type*} [∀ S, AddCommGroup (P S)] [∀ S, Module R (P S)]
  [∀ S, AddCommMonoid (Q S)] [∀ S, Module R (Q S)]

/-- The component of `(⊕ f) X (⊕ g)` from `S` to `T` is `f_T X_{S,T} g_S`. -/
private theorem proj_comp_piMap_comp_perturbationSeries_comp_piMap_comp_single
    (f : ∀ S, C S →ₗ[R] P S) (g : ∀ S, Q S →ₗ[R] C S) (S T : Finset ι) :
    LinearMap.proj T ∘ₗ (LinearMap.piMap f ∘ₗ (LinearSpecialContraction.pi c).perturbationSeries
        (H.total - H.vertexDifferential) ∘ₗ LinearMap.piMap g) ∘ₗ LinearMap.single R Q S =
      f T ∘ₗ H.transferSeries c S T ∘ₗ g S := by
  rw [transferSeries_def]
  simp only [LinearMap.comp_assoc, LinearMap.piMap_comp_single]
  rw [← LinearMap.comp_assoc _ (LinearMap.piMap f), LinearMap.proj_comp_piMap,
    LinearMap.comp_assoc]

/-- The component of `⊕ a - (⊕ f) X (⊕ g)` from `S` to `S` is `a_S`. -/
private theorem proj_comp_piMap_sub_comp_single_self (a : ∀ S, Q S →ₗ[R] P S)
    (f : ∀ S, C S →ₗ[R] P S) (g : ∀ S, Q S →ₗ[R] C S) (S : Finset ι) :
    LinearMap.proj S ∘ₗ (LinearMap.piMap a - LinearMap.piMap f ∘ₗ
        (LinearSpecialContraction.pi c).perturbationSeries (H.total - H.vertexDifferential) ∘ₗ
          LinearMap.piMap g) ∘ₗ LinearMap.single R Q S = a S := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub,
    proj_comp_piMap_comp_perturbationSeries_comp_piMap_comp_single, transferSeries_self,
    LinearMap.zero_comp, LinearMap.comp_zero, sub_zero, LinearMap.proj_comp_piMap_comp_single_same]

/-- Between distinct vertices, the component of `⊕ a - (⊕ f) X (⊕ g)` from `S` to `T` is
`-f_T X_{S,T} g_S`. -/
private theorem proj_comp_piMap_sub_comp_single_of_ne (a : ∀ S, Q S →ₗ[R] P S)
    (f : ∀ S, C S →ₗ[R] P S) (g : ∀ S, Q S →ₗ[R] C S) {S T : Finset ι} (h : S ≠ T) :
    LinearMap.proj T ∘ₗ (LinearMap.piMap a - LinearMap.piMap f ∘ₗ
        (LinearSpecialContraction.pi c).perturbationSeries (H.total - H.vertexDifferential) ∘ₗ
          LinearMap.piMap g) ∘ₗ LinearMap.single R Q S =
      -(f T ∘ₗ H.transferSeries c S T ∘ₗ g S) := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub,
    proj_comp_piMap_comp_perturbationSeries_comp_piMap_comp_single,
    LinearMap.proj_comp_piMap_comp_single_ne _ h, zero_sub]

/-- The component of `⊕ a - (⊕ f) X (⊕ g)` from `S` to `T` vanishes unless `S ⊆ T`. -/
private theorem proj_comp_piMap_sub_comp_single_of_not_subset (a : ∀ S, Q S →ₗ[R] P S)
    (f : ∀ S, C S →ₗ[R] P S) (g : ∀ S, Q S →ₗ[R] C S) {S T : Finset ι} (h : ¬S ⊆ T) :
    LinearMap.proj T ∘ₗ (LinearMap.piMap a - LinearMap.piMap f ∘ₗ
        (LinearSpecialContraction.pi c).perturbationSeries (H.total - H.vertexDifferential) ∘ₗ
          LinearMap.piMap g) ∘ₗ LinearMap.single R Q S = 0 := by
  rw [H.proj_comp_piMap_sub_comp_single_of_ne c a f g fun h' ↦ h h'.subset,
    H.transferSeries_eq_zero_of_not_ssubset c fun h' ↦ h h'.subset, LinearMap.zero_comp,
    LinearMap.comp_zero, neg_zero]

end Components

/-- The component from `S` to `T` of the transferred differential `dN + p X i`. -/
private theorem proj_comp_perturbedDifferential_comp_single (S T : Finset ι) :
    LinearMap.proj T ∘ₗ (LinearSpecialContraction.pi c).perturbedDifferential
        (H.total - H.vertexDifferential) ∘ₗ LinearMap.single R N S =
      LinearMap.proj T ∘ₗ LinearMap.piMap dN ∘ₗ LinearMap.single R N S +
        (c T).proj ∘ₗ H.transferSeries c S T ∘ₗ (c S).incl := by
  rw [LinearSpecialContraction.perturbedDifferential_def, LinearMap.add_comp, LinearMap.comp_add,
    LinearSpecialContraction.pi_proj, LinearSpecialContraction.pi_incl,
    proj_comp_piMap_comp_perturbationSeries_comp_piMap_comp_single]

/-- The transferred differential has no component from `S` to `T` unless `S ⊆ T`. -/
private theorem proj_comp_perturbedDifferential_comp_single_of_not_subset {S T : Finset ι}
    (h : ¬S ⊆ T) :
    LinearMap.proj T ∘ₗ (LinearSpecialContraction.pi c).perturbedDifferential
        (H.total - H.vertexDifferential) ∘ₗ LinearMap.single R N S = 0 := by
  rw [H.proj_comp_perturbedDifferential_comp_single c,
    H.transferSeries_eq_zero_of_not_ssubset c fun h' ↦ h h'.subset, LinearMap.zero_comp,
    LinearMap.comp_zero, add_zero, LinearMap.proj_comp_piMap_comp_single_ne _ fun h' ↦ h h'.subset]

/-! ### The transferred hypercube -/

/-- **The transferred hypercube.** Given special contractions `c S` of the vertex complexes
`(C S, D_{S,S})` of `H` onto complexes `(N S, dN S)`, the hypercube on the modules `N S` with the
vertex differentials `dN S` and the arrows `p_T X_{S,T} i_S` between distinct vertices
(`TauCeti.ChainHypercube.arrow_transfer_of_ne`). Its total differential is the transferred
differential `dN + p X i` of the basic perturbation lemma. -/
noncomputable def transfer : ChainHypercube R N :=
  ofTotal ((LinearSpecialContraction.pi c).perturbedDifferential (H.total - H.vertexDifferential))
    (fun _ _ ↦ H.proj_comp_perturbedDifferential_comp_single_of_not_subset c)
    ((LinearSpecialContraction.pi c).perturbedDifferential_comp_perturbedDifferential_eq_zero _
      H.perturbation_sq (by
        rw [← vertexDifferential_def, vertexDifferential_comp_vertexDifferential]))

/-- The total differential of the transferred hypercube is the transferred differential
`dN + p X i` of the product of the vertex contractions. -/
@[simp]
theorem total_transfer :
    (H.transfer c).total = (LinearSpecialContraction.pi c).perturbedDifferential
      (H.total - H.vertexDifferential) :=
  total_ofTotal _ _ _

/-- The vertex complexes of the transferred hypercube are the complexes `(N S, dN S)`. -/
@[simp]
theorem arrow_transfer_self (S : Finset ι) : (H.transfer c).arrow S S = dN S := by
  rw [transfer, arrow_ofTotal, H.proj_comp_perturbedDifferential_comp_single c,
    transferSeries_self, LinearMap.zero_comp, LinearMap.comp_zero, add_zero,
    LinearMap.proj_comp_piMap_comp_single_same]

/-- Between distinct vertices, the arrow of the transferred hypercube is `p_T X_{S,T} i_S`. -/
theorem arrow_transfer_of_ne {S T : Finset ι} (h : S ≠ T) :
    (H.transfer c).arrow S T = (c T).proj ∘ₗ H.transferSeries c S T ∘ₗ (c S).incl := by
  rw [transfer, arrow_ofTotal, H.proj_comp_perturbedDifferential_comp_single c,
    LinearMap.proj_comp_piMap_comp_single_ne _ h, zero_add]

/-- Along an edge `S ⋖ T`, the arrow of the transferred hypercube is `p_T D_{S,T} i_S`. -/
theorem arrow_transfer_of_covBy {S T : Finset ι} (h : S ⋖ T) :
    (H.transfer c).arrow S T = (c T).proj ∘ₗ H.arrow S T ∘ₗ (c S).incl := by
  rw [H.arrow_transfer_of_ne c h.ne, H.transferSeries_of_covBy c h]

/-- If `X_{S,T}` is `D_{S,T}` minus a sum over the vertices strictly between `S` and `T` of maps
that vanish after `p_T` and before `i_S`, then the transferred arrow from `S` to `T` is
`p_T D_{S,T} i_S`. -/
private theorem arrow_transfer_eq_of_transferSeries_eq_sub_sum {S T : Finset ι} (h : S ≠ T)
    (F : Finset ι → (C S →ₗ[R] C T))
    (hX : H.transferSeries c S T = H.arrow S T - ∑ U ∈ Ioo S T, F U)
    (hF : ∀ U ∈ Ioo S T, (c T).proj ∘ₗ F U ∘ₗ (c S).incl = 0) :
    (H.transfer c).arrow S T = (c T).proj ∘ₗ H.arrow S T ∘ₗ (c S).incl := by
  rw [H.arrow_transfer_of_ne c h, hX, LinearMap.sub_comp, LinearMap.comp_sub, sub_eq_self,
    LinearMap.finsetSum_comp, LinearMap.comp_finsetSum]
  exact sum_eq_zero hF

/-- **Vanishing of the higher terms of a transferred arrow, at the target.** If `p_T D_{U,T} h_U`
vanishes for every vertex `U` strictly between `S` and `T`, then every path of length at least two
contributes nothing, and the transferred arrow from `S` to `T` is `p_T D_{S,T} i_S`, as along an
edge. -/
theorem arrow_transfer_eq_of_proj_comp_arrow_comp_homotopy_eq_zero {S T : Finset ι} (h : S ≠ T)
    (hv : ∀ U ∈ Ioo S T, (c T).proj ∘ₗ H.arrow U T ∘ₗ (c U).homotopy = 0) :
    (H.transfer c).arrow S T = (c T).proj ∘ₗ H.arrow S T ∘ₗ (c S).incl := by
  simp only [← LinearMap.comp_assoc] at hv
  refine H.arrow_transfer_eq_of_transferSeries_eq_sub_sum c h _ (H.transferSeries_eq_sub_sum c h)
    fun U hU ↦ ?_
  simp only [← LinearMap.comp_assoc, hv U hU, LinearMap.zero_comp]

/-- **Vanishing of the higher terms of a transferred arrow, at the source.** If `h_U D_{S,U} i_S`
vanishes for every vertex `U` strictly between `S` and `T`, then every path of length at least two
contributes nothing, and the transferred arrow from `S` to `T` is `p_T D_{S,T} i_S`, as along an
edge. -/
theorem arrow_transfer_eq_of_homotopy_comp_arrow_comp_incl_eq_zero {S T : Finset ι} (h : S ≠ T)
    (hv : ∀ U ∈ Ioo S T, (c U).homotopy ∘ₗ H.arrow S U ∘ₗ (c S).incl = 0) :
    (H.transfer c).arrow S T = (c T).proj ∘ₗ H.arrow S T ∘ₗ (c S).incl :=
  H.arrow_transfer_eq_of_transferSeries_eq_sub_sum c h _ (H.transferSeries_eq_sub_sum_comp c h)
    fun U hU ↦ by simp only [LinearMap.comp_assoc, hv U hU, LinearMap.comp_zero]

/-! ### The contraction onto the transferred hypercube -/

/-- **The total complex of `H` contracts onto that of the transferred hypercube**: the special
contraction given by the basic perturbation lemma, with inclusion `i - h X i`, projection
`p - p X h` and homotopy `h - h X h`, where `i`, `p` and `h` are the direct sums of the maps of
the vertex contractions. -/
noncomputable def transferContraction : LinearSpecialContraction H.total (H.transfer c).total :=
  ((LinearSpecialContraction.pi c).perturb (H.total - H.vertexDifferential) H.perturbation_sq
    (H.isUnit_one_add_mul_pi_homotopy c)).copy _ _ _ H.piMap_add_total_sub_vertexDifferential
    (H.total_transfer c).symm rfl rfl rfl

/-- The inclusion of the contraction is `i - h X i`. -/
theorem transferContraction_incl :
    (H.transferContraction c).incl = LinearMap.piMap (fun S ↦ (c S).incl) -
      LinearMap.piMap (fun S ↦ (c S).homotopy) ∘ₗ (LinearSpecialContraction.pi c).perturbationSeries
        (H.total - H.vertexDifferential) ∘ₗ LinearMap.piMap (fun S ↦ (c S).incl) := by
  rw [transferContraction, LinearSpecialContraction.copy_incl,
    LinearSpecialContraction.perturb_incl, LinearSpecialContraction.pi_incl,
    LinearSpecialContraction.pi_homotopy]

/-- The projection of the contraction is `p - p X h`. -/
theorem transferContraction_proj :
    (H.transferContraction c).proj = LinearMap.piMap (fun S ↦ (c S).proj) -
      LinearMap.piMap (fun S ↦ (c S).proj) ∘ₗ (LinearSpecialContraction.pi c).perturbationSeries
        (H.total - H.vertexDifferential) ∘ₗ LinearMap.piMap (fun S ↦ (c S).homotopy) := by
  rw [transferContraction, LinearSpecialContraction.copy_proj,
    LinearSpecialContraction.perturb_proj, LinearSpecialContraction.pi_proj,
    LinearSpecialContraction.pi_homotopy]

/-- The homotopy of the contraction is `h - h X h`. -/
theorem transferContraction_homotopy :
    (H.transferContraction c).homotopy = LinearMap.piMap (fun S ↦ (c S).homotopy) -
      LinearMap.piMap (fun S ↦ (c S).homotopy) ∘ₗ
        (LinearSpecialContraction.pi c).perturbationSeries (H.total - H.vertexDifferential) ∘ₗ
          LinearMap.piMap (fun S ↦ (c S).homotopy) := by
  rw [transferContraction, LinearSpecialContraction.copy_homotopy,
    LinearSpecialContraction.perturb_homotopy, LinearSpecialContraction.pi_homotopy]

/-- The inclusion of the total complex of the transferred hypercube, as a map of hypercubes. -/
noncomputable def transferIncl : Hom (H.transfer c) H :=
  Hom.ofTotal (H.transferContraction c).incl
    (fun _ _ h ↦ by
      rw [transferContraction_incl]
      exact H.proj_comp_piMap_sub_comp_single_of_not_subset c _ _ _ h)
    (H.transferContraction c).dM_comp_incl

/-- The projection onto the total complex of the transferred hypercube, as a map of
hypercubes. -/
noncomputable def transferProj : Hom H (H.transfer c) :=
  Hom.ofTotal (H.transferContraction c).proj
    (fun _ _ h ↦ by
      rw [transferContraction_proj]
      exact H.proj_comp_piMap_sub_comp_single_of_not_subset c _ _ _ h)
    (H.transferContraction c).proj_comp_dM.symm

/-- The total map of `transferIncl` is the inclusion of `transferContraction`. -/
@[simp]
theorem total_transferIncl : (H.transferIncl c).total = (H.transferContraction c).incl :=
  Hom.total_ofTotal _ _ _

/-- The total map of `transferProj` is the projection of `transferContraction`. -/
@[simp]
theorem total_transferProj : (H.transferProj c).total = (H.transferContraction c).proj :=
  Hom.total_ofTotal _ _ _

/-- The homotopy of the contraction onto the transferred hypercube, as a homotopy of hypercube
maps from the identity of `H` to the inclusion after the projection. -/
noncomputable def transferHomotopy :
    Hom.Homotopy (Hom.id H) ((H.transferIncl c).comp (H.transferProj c)) :=
  Hom.Homotopy.ofTotal (H.transferContraction c).homotopy
    (fun _ _ h ↦ by
      rw [transferContraction_homotopy]
      exact H.proj_comp_piMap_sub_comp_single_of_not_subset c _ _ _ h)
    (by
      rw [Hom.total_id, Hom.total_comp, total_transferIncl, total_transferProj]
      exact (H.transferContraction c).dM_comp_homotopy_add_homotopy_comp_dM.symm)

/-- The total homotopy of `transferHomotopy` is the homotopy of `transferContraction`. -/
@[simp]
theorem total_transferHomotopy :
    (H.transferHomotopy c).total = (H.transferContraction c).homotopy :=
  Hom.Homotopy.total_ofTotal _ _ _

/-- **The projection after the inclusion is the identity** of the transferred hypercube. -/
@[simp]
theorem transferProj_comp_transferIncl :
    (H.transferProj c).comp (H.transferIncl c) = Hom.id (H.transfer c) :=
  Hom.total_injective (by
    rw [Hom.total_comp, total_transferProj, total_transferIncl, Hom.total_id]
    exact (H.transferContraction c).proj_comp_incl)

/-! ### The components of the inclusion, projection and homotopy -/

/-- At a vertex, the inclusion is the inclusion `i_S` of the vertex contraction. -/
@[simp]
theorem arrow_transferIncl_self (S : Finset ι) : (H.transferIncl c).arrow S S = (c S).incl := by
  rw [transferIncl, Hom.arrow_ofTotal, transferContraction_incl]
  exact H.proj_comp_piMap_sub_comp_single_self c _ _ _ S

/-- Between distinct vertices, the component of the inclusion is `-h_T X_{S,T} i_S`. -/
theorem arrow_transferIncl_of_ne {S T : Finset ι} (h : S ≠ T) :
    (H.transferIncl c).arrow S T = -((c T).homotopy ∘ₗ H.transferSeries c S T ∘ₗ (c S).incl) := by
  rw [transferIncl, Hom.arrow_ofTotal, transferContraction_incl]
  exact H.proj_comp_piMap_sub_comp_single_of_ne c _ _ _ h

/-- At a vertex, the projection is the projection `p_S` of the vertex contraction. -/
@[simp]
theorem arrow_transferProj_self (S : Finset ι) : (H.transferProj c).arrow S S = (c S).proj := by
  rw [transferProj, Hom.arrow_ofTotal, transferContraction_proj]
  exact H.proj_comp_piMap_sub_comp_single_self c _ _ _ S

/-- Between distinct vertices, the component of the projection is `-p_T X_{S,T} h_S`. -/
theorem arrow_transferProj_of_ne {S T : Finset ι} (h : S ≠ T) :
    (H.transferProj c).arrow S T = -((c T).proj ∘ₗ H.transferSeries c S T ∘ₗ (c S).homotopy) := by
  rw [transferProj, Hom.arrow_ofTotal, transferContraction_proj]
  exact H.proj_comp_piMap_sub_comp_single_of_ne c _ _ _ h

/-- At a vertex, the homotopy is the homotopy `h_S` of the vertex contraction. -/
@[simp]
theorem arrow_transferHomotopy_self (S : Finset ι) :
    (H.transferHomotopy c).arrow S S = (c S).homotopy := by
  rw [transferHomotopy, Hom.Homotopy.arrow_ofTotal, transferContraction_homotopy]
  exact H.proj_comp_piMap_sub_comp_single_self c _ _ _ S

/-- Between distinct vertices, the component of the homotopy is `-h_T X_{S,T} h_S`. -/
theorem arrow_transferHomotopy_of_ne {S T : Finset ι} (h : S ≠ T) :
    (H.transferHomotopy c).arrow S T =
      -((c T).homotopy ∘ₗ H.transferSeries c S T ∘ₗ (c S).homotopy) := by
  rw [transferHomotopy, Hom.Homotopy.arrow_ofTotal, transferContraction_homotopy]
  exact H.proj_comp_piMap_sub_comp_single_of_ne c _ _ _ h

end TauCeti.ChainHypercube
