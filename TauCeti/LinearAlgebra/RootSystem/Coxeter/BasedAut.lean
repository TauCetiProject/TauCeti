/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.LinearAlgebra.RootSystem.Component.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import Mathlib.GroupTheory.Perm.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism.Length
import TauCeti.LinearAlgebra.RootSystem.Base.Basic

/-!
# Based automorphisms as diagram automorphisms of the Weyl group

Let `b` be a base of a finite reduced crystallographic root pairing `P` with Weyl group `W`. A based
automorphism preserves the Cartan matrix, so its permutation
`RootPairing.Base.basedAutSupportPerm` of the simple roots is a diagram automorphism of the Coxeter
matrix of `b`. Conjugation by the automorphism is the automorphism of `W` that this diagram
automorphism induces. The lemmas on `CoxeterSystem.diagramAut`, such as its effect on lengths and on
standard parabolic subgroups, therefore apply to `RootPairing.Base.conjWeylGroup`.

## Main results

* `TauCeti.coxeterMatrixOfBase_basedAutSupportPerm`: a based automorphism preserves the Coxeter
  matrix.
* `TauCeti.conjWeylGroup_eq_diagramAut`: conjugation by a based automorphism is the diagram
  automorphism of the Weyl group given by the permutation of the simple roots.
* `TauCeti.conjWeylGroup_mem_parabolic_image_iff`: conjugation by a based automorphism `δ` carries
  the standard parabolic subgroup `W_J` to `W_{δ J}`.
* `RootPairing.Base.exists_mem_root'_ne_zero_of_reachable`: if a based automorphism `σ` permutes the
  components of the Dynkin diagram transitively, a coweight that is not orthogonal to all roots is
  not orthogonal to any nonempty `σ`-stable union of components.
-/

public section

namespace RootPairing.Base

open Set

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {b : P.Base}

/-- **Transitive action on the components.** Suppose that `σ` permutes the connected components of
the graph of nonorthogonal simple roots, the underlying graph of the Dynkin diagram, transitively.
If `λ` is not orthogonal to all roots, then every nonempty `σ`-stable set `J` of simple roots that
is orthogonal to its complement contains a simple root that does not vanish on `λ`. -/
theorem exists_mem_root'_ne_zero_of_reachable {σ : b.basedAut}
    (hσ : ∀ i k : b.support, ∃ n : ℕ,
      (P.nonorthogonalGraph.comap (↑)).Reachable ((b.basedAutSupportPerm σ ^ n) i) k)
    {lam : N} (h0 : ∃ i, P.root' i lam ≠ 0) {J : Set b.support} (hJ : J.Nonempty)
    (hJσ : b.basedAutSupportPerm σ '' J = J) (hJJ : ∀ i ∈ J, ∀ k ∉ J, P.IsOrthogonal i k) :
    ∃ i ∈ J, P.root' i lam ≠ 0 := by
  -- The set `J` is a union of components, so it contains all simple roots.
  have hadj ⦃i k : b.support⦄ (hik : (P.nonorthogonalGraph.comap (↑)).Adj i k) (hi : i ∈ J) :
      k ∈ J := by_contra fun hk ↦ (P.nonorthogonalGraph_adj.mp hik).2 (hJJ i hi k hk)
  have hσJ : MapsTo (b.basedAutSupportPerm σ) J J := mapsTo_iff_image_subset.mpr hJσ.subset
  obtain ⟨i, hi⟩ := hJ
  by_contra! h
  -- So all simple roots vanish on `λ`, and hence all roots.
  obtain ⟨k, hk⟩ := h0
  refine hk (P.flip.coroot'_eq_zero_of_forall_mem_support b.flip (fun m hm ↦ ?_) k)
  obtain ⟨n, hn⟩ := hσ i ⟨m, hm⟩
  exact h ⟨m, hm⟩ (hn.imp_of_adj (p := (· ∈ J)) hadj (hσJ.perm_pow n hi))

end RootPairing.Base

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]

/-- A based automorphism preserves the Coxeter matrix of the base. -/
theorem coxeterMatrixOfBase_basedAutSupportPerm (b : P.Base) (δ : b.basedAut) (i j : b.support) :
    coxeterMatrixOfBase P b (b.basedAutSupportPerm δ i) (b.basedAutSupportPerm δ j) =
      coxeterMatrixOfBase P b i j := by
  simp only [coxeterMatrixOfBase_apply, Base.cartanMatrix, Base.cartanMatrixIn_def,
    Base.coe_basedAutSupportPerm_apply, Hom.pairingIn_indexEquiv]

variable {P} [P.IsReduced] {b : P.Base}

/-- **Conjugation by a based automorphism `δ` is a diagram automorphism of the Weyl group**: it is
the automorphism of the Coxeter system induced by the permutation of the simple roots by `δ`. -/
theorem conjWeylGroup_eq_diagramAut (δ : b.basedAut) :
    b.conjWeylGroup δ = (weylCoxeterSystem P b).diagramAut (b.basedAutSupportPerm δ)
      (coxeterMatrixOfBase_basedAutSupportPerm P b δ) :=
  MulEquiv.toMonoidHom_injective <|
    (weylCoxeterSystem P b).eq_diagramAut_of_forall_apply_simple_eq _ _ _ fun i ↦ by simp

/-- **Conjugation by a based automorphism `δ` carries the standard parabolic subgroup `W_J` to
`W_{δ J}`.** -/
@[simp]
theorem conjWeylGroup_mem_parabolic_image_iff {δ : b.basedAut} {J : Set b.support}
    {w : P.weylGroup} :
    b.conjWeylGroup δ w ∈ (weylCoxeterSystem P b).parabolic (b.basedAutSupportPerm δ '' J) ↔
      w ∈ (weylCoxeterSystem P b).parabolic J := by
  rw [conjWeylGroup_eq_diagramAut, CoxeterSystem.diagramAut_mem_parabolic_image_iff]

end TauCeti
