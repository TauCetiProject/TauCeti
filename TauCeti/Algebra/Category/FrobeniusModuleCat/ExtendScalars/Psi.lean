/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Psi

/-!
# The operator `ψ` of a base change

Let `f : S →+* S'` intertwine endomorphisms `σ` of `S` and `σ'` of `S'`, and let `r` and `r'` be
scalar `ψ` operators on `S` and `S'` (additive maps with `r (σ a * s) = a * r s`, and likewise for
`r'`) compatible with `f`, in the sense that `r' (f s) = f (r s)`. For a linearized Frobenius
module `M` over `(S, σ)`, the operator `ψ` of the base change `S' ⊗_{S,f} M` along `r'` then
extends the operator `ψ` of `M` along `r`:

`ψ (1 ⊗ m) = 1 ⊗ ψ m`.

Since `ψ (σ' t • x) = t • ψ x`, this determines `ψ` on the `σ' (S')`-span of the elements
`1 ⊗ m`, but not on all of `S' ⊗_{S,f} M`. The compatibility of `r` and `r'` cannot be dropped:
for the unit module `S`, whose base change is the unit module `S'` and whose `ψ` is `r`, the
conclusion is exactly this compatibility.

## Main results

* `TauCeti.FrobeniusModuleCat.extendScalars_psi_one_tmul`: `ψ (1 ⊗ m) = 1 ⊗ ψ m`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6.
-/

public section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S S' : Type u} [CommRing S] [CommRing S'] {σ : S →+* S} {σ' : S' →+* S'}
  (f : S →+* S') (h : f.comp σ = σ'.comp f)
  {r : (ModuleCat.restrictScalars σ).obj (ModuleCat.of S S) →ₗ[S] S}
  {r' : (ModuleCat.restrictScalars σ').obj (ModuleCat.of S' S') →ₗ[S'] S'}

/-- **`ψ` commutes with base change.** If the scalar `ψ` operators satisfy `r' (f s) = f (r s)`,
then the operator `ψ` of the base change along `f` sends `1 ⊗ m` to `1 ⊗ ψ m`. -/
theorem extendScalars_psi_one_tmul (hr : ∀ s : S, r' (f s) = f (r s)) (M : FrobeniusModuleCat σ)
    (m : M.carrier) :
    ((extendScalars f h).obj M).psi r' ((1 : S') ⊗ₜ[S,f] m) = (1 : S') ⊗ₜ[S,f] M.psi r m := by
  -- Both sides are additive in `m`, and every `m` is a sum of elements `s • F m'`. As in
  -- `extendScalars_frobenius_tmul`, the pure tensors live in `S' ⊗[S] M` rather than in the base
  -- change, where `ψ` and the scalar action are stated; the two agree only up to unfolding, so the
  -- steps are chained with `trans` rather than rewritten.
  have key (s : S) (m' : M.carrier) :
      ((extendScalars f h).obj M).psi r' ((1 : S') ⊗ₜ[S,f] (s • M.frobenius m')) =
        (1 : S') ⊗ₜ[S,f] M.psi r (s • M.frobenius m') := by
    have hF : ((extendScalars f h).obj M).frobenius ((1 : S') ⊗ₜ[S,f] m') =
        (1 : S') ⊗ₜ[S,f] M.frobenius m' := by
      rw [extendScalars_frobenius_tmul, map_one]
    have h₁ := (ModuleCat.ExtendScalars.one_tmul_smul f M.carrier s (M.frobenius m')).trans
      ((ModuleCat.ExtendScalars.smul_one_tmul f (f s) (M.frobenius m')).symm.trans
        (congrArg (fun x : ((extendScalars f h).obj M).carrier ↦ f s • x) hF.symm))
    refine (congrArg _ h₁).trans ((psi_smul_frobenius r' _ (f s) _).trans ?_)
    refine (congrArg (fun c : S' ↦ HSMul.hSMul (β := ((extendScalars f h).obj M).carrier) c
      ((1 : S') ⊗ₜ[S,f] m')) (hr s)).trans
      ((ModuleCat.ExtendScalars.smul_one_tmul f _ m').trans ?_)
    exact (ModuleCat.ExtendScalars.one_tmul_smul f M.carrier (r s) m').symm.trans
      (congrArg _ (psi_smul_frobenius r M s m').symm)
  -- `m ↦ 1 ⊗ m` is the unit of the extension-restriction adjunction.
  let U := ((ModuleCat.extendRestrictScalarsAdj f).unit.app M.carrier).hom.toAddMonoidHom
  let E := AddMonoidHom.eqLocusM ((((extendScalars f h).obj M).psi r').hom.toAddMonoidHom.comp U)
    (U.comp (M.psi r).hom.toAddMonoidHom)
  obtain ⟨t, rfl⟩ : ∃ t, M.linearization.hom t = m := ⟨M.linearization.inv m, by simp⟩
  -- Membership in the equalizer `E` of two additive maps is, by definition, the equation between
  -- their values, which is the goal.
  change M.linearization.hom t ∈ E
  induction t using TensorProduct.inductionOn with
  | tmul s m' =>
    exact (congrArg (· ∈ E) (M.linearization_hom_tmul s m')).mpr (key s m')
  | add x y hx hy =>
    exact (congrArg (· ∈ E) (map_add M.linearization.hom.hom x y)).mpr (E.add_mem hx hy)

end TauCeti.FrobeniusModuleCat
