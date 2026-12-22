/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Surjective
import TauCeti.Algebra.Coalgebra.Comodule.Finite.LinearlyReductive

/-!
# Corestriction to a linearly reductive coalgebra

Let `f : C →ₗc[k] D` be a morphism of coalgebras over a field `k`. If `f` is surjective, then every
finite `D`-comodule is a subquotient of the corestriction of a finite `C`-comodule
(`CoalgHom.exists_mono_epi_of_surjective`). This file proves that it is a retract of such a
corestriction if `D` is linearly reductive. The converse holds too, so this property characterizes
the surjective morphisms to a linearly reductive coalgebra.

For affine group schemes over `k`, let `H` be a linearly reductive closed subgroup of `G`. Every
finite-dimensional representation of `H` is a direct summand of the restriction of a
finite-dimensional representation of `G`. The group `G` does not have to be linearly reductive.

## Main results

* `CoalgHom.exists_retract_corestrict_of_isLinearlyReductive`: finite comodules over a linearly
  reductive coalgebra are retracts of corestrictions along a surjective morphism.
* `CoalgHom.surjective_iff_forall_exists_retract_corestrict`: this property is equivalent to
  surjectivity.
-/

public section

open CategoryTheory Limits TauCeti

namespace CoalgHom

universe u v w x

variable {k : Type u} [Field k] {C : Type v} {D : Type w} [AddCommGroup C] [Module k C]
  [Coalgebra k C] [AddCommGroup D] [Module k D] [Coalgebra k D]

/-- **Finite comodules over a linearly reductive coalgebra are retracts of corestrictions.** Let
`f : C → D` be a surjective morphism of coalgebras over a field, where `D` is linearly reductive.
Then every finite `D`-comodule is a retract of the corestriction along `f` of a finite
`C`-comodule. -/
theorem exists_retract_corestrict_of_isLinearlyReductive (f : C →ₗc[k] D)
    (hf : Function.Surjective f) (hD : Coalgebra.IsLinearlyReductive.{u, w, u} k D)
    (M : FGComoduleCat.{u, w, max u x} k D) :
    ∃ Y : FGComoduleCat.{u, v, max u x} k C,
      Nonempty (Retract M ((FGComoduleCat.corestrict f).obj Y)) := by
  obtain ⟨Y, Z, i, p, hi, hp⟩ := exists_mono_epi_of_surjective.{u, v, w, x} f hf M
  -- The monomorphism `i` and the epimorphism `p` split, because `D` is linearly reductive.
  let S : ShortComplex (FGComoduleCat.{u, w, max u x} k D) :=
    .mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact :=
    { exact := S.exact_of_f_is_kernel (kernelIsKernel p)
      mono_f := inferInstanceAs (Mono (kernel.ι p))
      epi_g := hp }
  obtain ⟨σ⟩ := S.nonempty_splitting_of_isCompletelyReducible hS hD.isCompletelyReducible
  have := FGComoduleCat.isSplitMono_of_isCompletelyReducible
    (hD.isCompletelyReducible (V := (FGComoduleCat.corestrict f).obj Y)) i
  exact ⟨Y, ⟨{
    i := σ.s ≫ i
    r := retraction i ≫ p
    retract := by rw [Category.assoc, IsSplitMono.id_assoc]; exact σ.s_g }⟩⟩

/-- A morphism `f : C → D` of coalgebras over a field, where `D` is linearly reductive, is
surjective exactly when every finite `D`-comodule is a retract of the corestriction along `f` of a
finite `C`-comodule. -/
theorem surjective_iff_forall_exists_retract_corestrict (f : C →ₗc[k] D)
    (hD : Coalgebra.IsLinearlyReductive.{u, w, u} k D) :
    Function.Surjective f ↔ ∀ M : FGComoduleCat.{u, w, max u x} k D,
      ∃ Y : FGComoduleCat.{u, v, max u x} k C,
        Nonempty (Retract M ((FGComoduleCat.corestrict f).obj Y)) := by
  refine ⟨fun hf M ↦ exists_retract_corestrict_of_isLinearlyReductive f hf hD M, fun h ↦ ?_⟩
  refine surjective_of_forall_exists_mono_epi.{u, v, w, x} f fun M ↦ ?_
  obtain ⟨Y, ⟨r⟩⟩ := h M
  exact ⟨Y, M, r.i, 𝟙 M, inferInstance, inferInstance⟩

end CoalgHom
