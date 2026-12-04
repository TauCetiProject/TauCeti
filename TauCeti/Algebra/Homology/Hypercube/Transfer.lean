/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Pi
public import TauCeti.Algebra.Homology.Contraction.Perturbation.Triangular
public import TauCeti.Algebra.Homology.Hypercube.Hom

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

(`TauCeti.ChainHypercube.transferSeries_eq_sub_sum`), with `X_{S,T} = 0` unless `S ⊂ T`. Unrolled,
`X_{S,T}` is the sum over the strictly increasing chains `S = U₀ ⊂ U₁ ⊂ ⋯ ⊂ U_m = T` of
`(-1)^(m-1) D_{U_{m-1},U_m} h ⋯ h D_{U₀,U₁}`. Along an edge `S ⋖ T` there is no intermediate
vertex and `X_{S,T} = D_{S,T}` (`TauCeti.ChainHypercube.transferSeries_of_covBy`).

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
* `TauCeti.ChainHypercube.transfer`: the hypercube transferred to the contracted vertices.
* `TauCeti.ChainHypercube.transferContraction`: the special contraction of the total complex of
  `H` onto that of the transferred hypercube.
* `TauCeti.ChainHypercube.transferIncl`, `TauCeti.ChainHypercube.transferProj`,
  `TauCeti.ChainHypercube.transferHomotopy`: its inclusion, projection and homotopy as maps and a
  homotopy of hypercubes.

## Main results

* `TauCeti.ChainHypercube.transferSeries_eq_sub_sum`: the recursion along strictly increasing
  paths.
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

/-- The component from `S` to `T` of the arrows between distinct vertices vanishes unless
`S ⊂ T`. -/
private theorem proj_comp_total_sub_vertexDifferential_comp_single_of_not_ssubset
    {S T : Finset ι} (h : ¬S ⊂ T) :
    LinearMap.proj T ∘ₗ (H.total - H.vertexDifferential) ∘ₗ LinearMap.single R C S = 0 :=
  (LinearMap.single_comp_proj_mul_mul_single_comp_proj_eq_zero_iff R C _ S T).1
    (H.isStrictlyTriangular_total_sub_vertexDifferential.mul_mul_eq_zero h)

/-- Between distinct vertices, the component of the arrows between distinct vertices is the arrow
of `H`. -/
private theorem proj_comp_total_sub_vertexDifferential_comp_single_of_ne {S T : Finset ι}
    (h : S ≠ T) :
    LinearMap.proj T ∘ₗ (H.total - H.vertexDifferential) ∘ₗ LinearMap.single R C S =
      H.arrow S T := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub, proj_comp_total_comp_single,
    H.proj_comp_vertexDifferential_comp_single_of_ne h, sub_zero]

/-! ### The components of the perturbation operator -/

/-- The component `X_{S,T} : C S → C T` of the perturbation operator `X = (1 + δ h)⁻¹ δ`, where `δ`
is the sum of the arrows of `H` between distinct vertices and `h` is the direct sum of the
homotopies of the vertex contractions. It is the sum over the strictly increasing chains
`S = U₀ ⊂ ⋯ ⊂ U_m = T` of `(-1)^(m-1) D_{U_{m-1},U_m} h ⋯ h D_{U₀,U₁}`, as the recursion
`TauCeti.ChainHypercube.transferSeries_eq_sub_sum` says. -/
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

/-- **The transfer recursion along strictly increasing paths.** Between distinct vertices,
`X_{S,T} = D_{S,T} - ∑_{S ⊂ U ⊂ T} D_{U,T} h_U X_{S,U}`. -/
theorem transferSeries_eq_sub_sum {S T : Finset ι} (h : S ≠ T) :
    H.transferSeries c S T =
      H.arrow S T - ∑ U ∈ Ioo S T, H.arrow U T ∘ₗ (c U).homotopy ∘ₗ H.transferSeries c S U := by
  -- The fixed-point equation `X = δ - δ h X`, read off componentwise.
  have hfix : (LinearSpecialContraction.pi c).perturbationSeries (H.total - H.vertexDifferential) =
      (H.total - H.vertexDifferential) - (H.total - H.vertexDifferential) ∘ₗ
        (LinearSpecialContraction.pi c).homotopy ∘ₗ
          (LinearSpecialContraction.pi c).perturbationSeries (H.total - H.vertexDifferential) := by
    rw [LinearSpecialContraction.comp_homotopy_comp_perturbationSeries _ _
      (H.isUnit_one_add_mul_pi_homotopy c), sub_sub_cancel]
  have hhX (U : Finset ι) : LinearMap.proj U ∘ₗ ((LinearSpecialContraction.pi c).homotopy ∘ₗ
      (LinearSpecialContraction.pi c).perturbationSeries (H.total - H.vertexDifferential)) ∘ₗ
        LinearMap.single R C S = (c U).homotopy ∘ₗ H.transferSeries c S U := by
    rw [transferSeries_def, LinearSpecialContraction.pi_homotopy, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc, LinearMap.proj_comp_piMap]
    simp only [LinearMap.comp_assoc]
  rw [transferSeries_def, hfix, LinearMap.sub_comp, LinearMap.comp_sub,
    H.proj_comp_total_sub_vertexDifferential_comp_single_of_ne h,
    LinearMap.proj_comp_comp_comp_single_eq_sum]
  simp only [hhX]
  congr 1
  -- Only the vertices strictly between `S` and `T` contribute.
  rw [← sum_subset (subset_univ (Ioo S T))]
  · refine sum_congr rfl fun U hU ↦ ?_
    rw [H.proj_comp_total_sub_vertexDifferential_comp_single_of_ne (mem_Ioo.1 hU).2.ne]
  · intro U _ hU
    rw [mem_Ioo, not_and_or] at hU
    rcases hU with hU | hU
    · rw [H.transferSeries_eq_zero_of_not_ssubset c hU, LinearMap.comp_zero, LinearMap.comp_zero]
    · rw [H.proj_comp_total_sub_vertexDifferential_comp_single_of_not_ssubset hU,
        LinearMap.zero_comp]

/-- Along an edge `S ⋖ T` of the cube there is no intermediate vertex, and `X_{S,T} = D_{S,T}`. -/
theorem transferSeries_of_covBy {S T : Finset ι} (h : S ⋖ T) :
    H.transferSeries c S T = H.arrow S T := by
  rw [H.transferSeries_eq_sub_sum c h.ne,
    sum_eq_zero fun U hU ↦ (h.2 (mem_Ioo.1 hU).1 (mem_Ioo.1 hU).2).elim, sub_zero]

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
    LinearMap.zero_comp, LinearMap.comp_zero, sub_zero, LinearMap.piMap_comp_single,
    ← LinearMap.comp_assoc, LinearMap.proj_comp_single_same, LinearMap.id_comp]

/-- Between distinct vertices, the component of `⊕ a - (⊕ f) X (⊕ g)` from `S` to `T` is
`-f_T X_{S,T} g_S`. -/
private theorem proj_comp_piMap_sub_comp_single_of_ne (a : ∀ S, Q S →ₗ[R] P S)
    (f : ∀ S, C S →ₗ[R] P S) (g : ∀ S, Q S →ₗ[R] C S) {S T : Finset ι} (h : S ≠ T) :
    LinearMap.proj T ∘ₗ (LinearMap.piMap a - LinearMap.piMap f ∘ₗ
        (LinearSpecialContraction.pi c).perturbationSeries (H.total - H.vertexDifferential) ∘ₗ
          LinearMap.piMap g) ∘ₗ LinearMap.single R Q S =
      -(f T ∘ₗ H.transferSeries c S T ∘ₗ g S) := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub,
    proj_comp_piMap_comp_perturbationSeries_comp_piMap_comp_single, LinearMap.piMap_comp_single,
    ← LinearMap.comp_assoc, LinearMap.proj_comp_single_ne _ _ T S h.symm, LinearMap.zero_comp,
    zero_sub]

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

/-! ### The transferred hypercube -/

/-- **The transferred hypercube.** Given special contractions `c S` of the vertex complexes
`(C S, D_{S,S})` of `H` onto complexes `(N S, dN S)`, the hypercube on the modules `N S` with the
vertex differentials `dN S` and the arrows `p_T X_{S,T} i_S` between distinct vertices
(`TauCeti.ChainHypercube.arrow_transfer_of_ne`). Its total differential is the transferred
differential `dN + p X i` of the basic perturbation lemma. -/
noncomputable def transfer : ChainHypercube R N :=
  ofTotal ((LinearSpecialContraction.pi c).perturbedDifferential (H.total - H.vertexDifferential))
    (fun S T hST ↦ by
      rw [H.proj_comp_perturbedDifferential_comp_single c,
        H.transferSeries_eq_zero_of_not_ssubset c fun h ↦ hST h.subset, LinearMap.zero_comp,
        LinearMap.comp_zero, add_zero, LinearMap.piMap_comp_single, ← LinearMap.comp_assoc,
        LinearMap.proj_comp_single_ne _ _ T S fun h ↦ hST h.symm.subset,
        LinearMap.zero_comp])
    ((LinearSpecialContraction.pi c).perturbedDifferential_comp_perturbedDifferential_eq_zero _
      H.perturbation_sq (by
        rw [← vertexDifferential_def, vertexDifferential_comp_vertexDifferential]))

/-- The total differential of the transferred hypercube is the transferred differential
`dN + p X i` of the product of the vertex contractions. -/
theorem total_transfer :
    (H.transfer c).total = (LinearSpecialContraction.pi c).perturbedDifferential
      (H.total - H.vertexDifferential) :=
  total_ofTotal _ _ _

/-- The vertex complexes of the transferred hypercube are the complexes `(N S, dN S)`. -/
@[simp]
theorem arrow_transfer_self (S : Finset ι) : (H.transfer c).arrow S S = dN S := by
  rw [transfer, arrow_ofTotal, H.proj_comp_perturbedDifferential_comp_single c,
    transferSeries_self, LinearMap.zero_comp, LinearMap.comp_zero, add_zero,
    LinearMap.piMap_comp_single, ← LinearMap.comp_assoc, LinearMap.proj_comp_single_same,
    LinearMap.id_comp]

/-- Between distinct vertices, the arrow of the transferred hypercube is `p_T X_{S,T} i_S`. -/
theorem arrow_transfer_of_ne {S T : Finset ι} (h : S ≠ T) :
    (H.transfer c).arrow S T = (c T).proj ∘ₗ H.transferSeries c S T ∘ₗ (c S).incl := by
  rw [transfer, arrow_ofTotal, H.proj_comp_perturbedDifferential_comp_single c,
    LinearMap.piMap_comp_single, ← LinearMap.comp_assoc,
    LinearMap.proj_comp_single_ne _ _ T S h.symm, LinearMap.zero_comp, zero_add]

/-- Along an edge `S ⋖ T`, the arrow of the transferred hypercube is `p_T D_{S,T} i_S`. -/
theorem arrow_transfer_of_covBy {S T : Finset ι} (h : S ⋖ T) :
    (H.transfer c).arrow S T = (c T).proj ∘ₗ H.arrow S T ∘ₗ (c S).incl := by
  rw [H.arrow_transfer_of_ne c h.ne, H.transferSeries_of_covBy c h]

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
