/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Coorientation.Pullback
public import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
public import TauCeti.Geometry.Manifold.Distribution.Quotient.Dual
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Naturality of the identification of the annihilator with the dual of the quotient

Let `D` be a distribution on `M`. At each point the annihilator `D⁰_x ⊆ T*_x M` is identified
with the dual of the normal space `T_x M ⧸ D x`
(`TauCeti.CotangentBundle.annihilatorSpaceEquivDualQuotient`), by `α ↦ ([v] ↦ α v)`, and these
identifications are the fibres of the bundle isomorphism `D⁰ ≅ (TM ⧸ D)*`
(`TauCeti.IsContMDiffDistribution.annihilatorDualQuotientDiffeomorph`). For a contact structure
`ξ` this is the identification `ξ⁰ ≅ L*` of the annihilator line with the dual of the contact line.
This file proves that the identification is natural: it commutes with pullback along local
diffeomorphisms, in particular along diffeomorphisms carrying one distribution onto the other, and
with restriction to open subsets.

Let `f : M → N` be a local diffeomorphism at `x` and let `D x` be the preimage of `D' (f x)` under
`df_x`. Two maps are induced by `df_x`: the pullback of annihilating covectors
`D'⁰_(f x) ≃ D⁰_x`, `p ↦ p ∘ df_x` (`IsLocalDiffeomorphAt.annihilatorPullback`), and the
isomorphism of normal spaces `T_x M ⧸ D x ≃ T_(f x) N ⧸ D' (f x)`, `[v] ↦ [df_x v]`
(`IsLocalDiffeomorphAt.mfderivQuotientEquiv`). The identification intertwines them: the functional
on `T_x M ⧸ D x` given by the pulled-back covector is the functional given by `p` composed with
the isomorphism of normal spaces
(`IsLocalDiffeomorphAt.annihilatorSpaceEquivDualQuotient_annihilatorPullback_apply`). Read in the
other direction, a covector `q ∈ D⁰_x` is carried to `q ∘ (df_x)⁻¹ ∈ D'⁰_(f x)`, and the
functional it gives takes at `[df_x v]` the value of the functional given by `q` at `[v]`
(`IsLocalDiffeomorphAt.annihilatorSpaceEquivDualQuotient_annihilatorPullback_symm_apply`); for a
diffeomorphism `h` this is the fibre map of its lift `Diffeomorph.annihilatorMap` to the
annihilators. For the inclusion of an open subset `U ⊆ M` the differentials are identities, so
restricting `D` to `U` does not change the identification
(`IsLocalDiffeomorphAt.annihilatorSpaceEquivDualQuotient_annihilatorPullback_subtype_val`).

All statements reduce to evaluating covectors on representatives,
`TauCeti.CotangentBundle.annihilatorSpaceEquivDualQuotient_apply_mk`.

## Main results

* `IsLocalDiffeomorphAt.annihilatorSpaceEquivDualQuotient_annihilatorPullback_apply`,
  `IsLocalDiffeomorphAt.annihilatorSpaceEquivDualQuotient_annihilatorPullback_symm_apply`: the
  identification `D⁰ ≅ (TM ⧸ D)*` commutes with pullback and pushforward along local
  diffeomorphisms.
* `IsLocalDiffeomorphAt.annihilatorSpaceEquivDualQuotient_annihilatorPullback_subtype_val`: it
  commutes with restriction to open subsets.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008, Section 1.1
  (the annihilator line and the contact line).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 11
  (pullbacks of covectors) and Chapter 19 (annihilators of distributions).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

open TauCeti TauCeti.CotangentBundle

/-! ### Pullback along local diffeomorphisms -/

section LocalDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {D' : Π y : N, Submodule ℝ (TangentSpace J y)}

namespace IsLocalDiffeomorphAt

/-- **The identification `D⁰ ≅ (TM ⧸ D)*` commutes with pullback.** Let `f` be a local
diffeomorphism at `x` with `D x` the preimage of `D' (f x)` under `df_x`. The functional on
`T_x M ⧸ D x` given by the pulled-back covector `p ∘ df_x` takes at `a` the value that the
functional on `T_(f x) N ⧸ D' (f x)` given by `p` takes at the image of `a` under the isomorphism
of normal spaces `[v] ↦ [df_x v]`. -/
@[simp]
theorem annihilatorSpaceEquivDualQuotient_annihilatorPullback_apply {n : WithTop ℕ∞} {f : M → N}
    {x : M} (hf : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0)
    (hD : (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (p : annihilatorSpace J D' (f x)) (a : TangentSpace I x ⧸ D x) :
    annihilatorSpaceEquivDualQuotient I D x (hf.annihilatorPullback hn hD p) a =
      annihilatorSpaceEquivDualQuotient J D' (f x) p (hf.mfderivQuotientEquiv hn hD.symm a) := by
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    simp

/-- **The identification `D⁰ ≅ (TM ⧸ D)*` commutes with pushforward.** Let `f` be a local
diffeomorphism at `x` with `D x` the preimage of `D' (f x)` under `df_x`. A covector `q ∈ D⁰_x`
corresponds to the covector `q ∘ (df_x)⁻¹ ∈ D'⁰_(f x)`, and the functional on
`T_(f x) N ⧸ D' (f x)` given by the latter takes at the image of `a` under the isomorphism of
normal spaces `[v] ↦ [df_x v]` the value that the functional given by `q` takes at `a`. -/
@[simp]
theorem annihilatorSpaceEquivDualQuotient_annihilatorPullback_symm_apply {n : WithTop ℕ∞}
    {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0)
    (hD : (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (q : annihilatorSpace I D x) (a : TangentSpace I x ⧸ D x) :
    annihilatorSpaceEquivDualQuotient J D' (f x) ((hf.annihilatorPullback hn hD).symm q)
        (hf.mfderivQuotientEquiv hn hD.symm a) =
      annihilatorSpaceEquivDualQuotient I D x q a := by
  rw [← hf.annihilatorSpaceEquivDualQuotient_annihilatorPullback_apply hn hD,
    LinearEquiv.apply_symm_apply]

/-- **The identification `D⁰ ≅ (TM ⧸ D)*` commutes with restriction to open subsets.** For an
open subset `U` of `M` and `x ∈ U`, the annihilator and the normal space of the restriction of `D`
to `U` at `x` are those of `D` at `x`, and pulling an annihilating covector back along the
inclusion of `U` does not change the functional it induces on the normal space. -/
@[simp]
theorem annihilatorSpaceEquivDualQuotient_annihilatorPullback_subtype_val
    {U : TopologicalSpace.Opens M} {x : U} {n : WithTop ℕ∞}
    (hf : IsLocalDiffeomorphAt I I n (Subtype.val : U → M) x) (hn : n ≠ 0)
    (p : annihilatorSpace I D x) :
    annihilatorSpaceEquivDualQuotient I (fun y : U ↦ D y) x
        (hf.annihilatorPullback hn (Submodule.comap_mfderiv_subtype_val _) p) =
      annihilatorSpaceEquivDualQuotient I D x p := by
  refine DFunLike.ext _ _ fun a ↦ ?_
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    -- `v` lies in `TangentSpace I x` for `x : U`, which is `TangentSpace I (x : M)` only after
    -- unfolding `TangentSpace`. The goal mixes the two, so it is not type-correct at the
    -- transparency used by `rw` and `simp`, and each step is a lemma applied as a term. The fibres
    -- are identified in the fourth step, where `Manifold.mfderiv_subtype_val_apply` reads `v` as a
    -- tangent vector of `M`, and in the last, where the functional given by `p` is evaluated on it.
    calc _ = (hf.annihilatorPullback hn (Submodule.comap_mfderiv_subtype_val _) p :
          TangentSpace I x →L[ℝ] ℝ) v := annihilatorSpaceEquivDualQuotient_apply_mk _ v
      _ = ((p : TangentSpace I (x : M) →L[ℝ] ℝ) ∘L mfderiv I I Subtype.val x) v :=
        DFunLike.congr_fun (hf.coe_annihilatorPullback_apply hn _ p) v
      _ = (p : TangentSpace I (x : M) →L[ℝ] ℝ) (mfderiv I I Subtype.val x v) :=
        ContinuousLinearMap.comp_apply _ _ v
      _ = (p : TangentSpace I (x : M) →L[ℝ] ℝ) v :=
        congrArg _ (Manifold.mfderiv_subtype_val_apply x v)
      _ = _ := (annihilatorSpaceEquivDualQuotient_apply_mk p v).symm

end IsLocalDiffeomorphAt

end LocalDiffeomorph
