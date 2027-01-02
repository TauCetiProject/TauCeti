/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.GroupTheory.Submonoid.Centralizer
public import TauCeti.Algebra.Group.Center
import TauCeti.CategoryTheory.Endomorphism.Power.Basic

/-!
# The colimit of an object along an endomorphism

For an endomorphism `t` of an object `X` of a category, `t.iterateColimit` is the colimit of the
sequence `X --t--> X --t--> X --t--> ⋯`, written `X[t⁻¹]`. The leg `colimit.ι t.iterateDiagram n`
from the `n`-th copy of `X` is to be read as `x ↦ t⁻ⁿ x`: the leg at `n` is the composite of `t`
with the leg at `n + 1` (`CategoryTheory.End.asHom_comp_colimit_ι_succ`), and more generally of
`tᵏ` with the leg at `n + k` (`CategoryTheory.End.pow_asHom_comp_colimit_ι`).

For a module `M` over a commutative ring `B` and `t ∈ B` acting on it, this is the localization
`M[1/t] = M ⊗_B B[1/t]`. For complexes of modules the colimit is computed degreewise; since
`B[1/t]` is flat it also models the derived tensor product `M ⊗ᴸ_B B[1/t]`, which is not formalised
here. The module counterpart, written with elements, is `Module.End.IterateColimit`.

An endomorphism `u` commuting with `t` acts on `X[t⁻¹]` by `t⁻ⁿ x ↦ t⁻ⁿ (u x)`; this is a monoid
homomorphism from the centralizer of `t` (`CategoryTheory.End.iterateColimitEnd`). The action of
`t` itself is invertible (`CategoryTheory.End.isUnit_iterateColimitEnd_self`), and if `t` is
nilpotent then `X[t⁻¹]` is zero (`CategoryTheory.End.isZero_iterateColimit_of_isNilpotent`).

## Main definitions

* `CategoryTheory.End.iterateDiagram t`: the sequence `X --t--> X --t--> ⋯`.
* `CategoryTheory.End.iterateColimit t`: its colimit `X[t⁻¹]`.
* `CategoryTheory.End.iterateColimitEnd t`: the action on `X[t⁻¹]` of the endomorphisms commuting
  with `t`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.End

variable {D : Type*} [Category* D] {X : D} (t : End X)

/-- The sequence `X --t--> X --t--> X --t--> ⋯` of an endomorphism `t`. -/
abbrev iterateDiagram : ℕ ⥤ D :=
  Functor.ofSequence fun _ ↦ t.asHom

variable [HasColimit t.iterateDiagram]

/-- The colimit `X[t⁻¹]` of the sequence `X --t--> X --t--> ⋯`, in which `t` becomes invertible
(`CategoryTheory.End.isUnit_iterateColimitEnd_self`). -/
abbrev iterateColimit : D :=
  colimit t.iterateDiagram

/-- The leg at `n` is `t` followed by the leg at `n + 1`: `t⁻ⁿ x = t⁻⁽ⁿ⁺¹⁾ (t x)`. -/
@[reassoc (attr := simp)]
theorem asHom_comp_colimit_ι_succ (n : ℕ) :
    t.asHom ≫ colimit.ι t.iterateDiagram (n + 1) = colimit.ι t.iterateDiagram n := by
  simpa using colimit.w t.iterateDiagram (homOfLE (Nat.le_add_right n 1))

/-- The leg at `n` is `tᵏ` followed by the leg at `n + k`. -/
@[reassoc]
theorem pow_asHom_comp_colimit_ι (n k : ℕ) :
    (t ^ k).asHom ≫ colimit.ι t.iterateDiagram (n + k) = colimit.ι t.iterateDiagram n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ_asHom, Category.assoc, show n + (k + 1) = n + 1 + k by omega, ih,
      asHom_comp_colimit_ι_succ]

/-- The leg at `n` is `tⁿ` followed by the leg at `0`: `x = t⁻ⁿ (tⁿ x)`. -/
@[reassoc (attr := simp)]
theorem pow_asHom_comp_colimit_ι_eq_colimit_ι_zero (n : ℕ) :
    (t ^ n).asHom ≫ colimit.ι t.iterateDiagram n = colimit.ι t.iterateDiagram 0 := by
  rw [← pow_asHom_comp_colimit_ι t 0 n, zero_add]

/-- The leg at `k * n` is `tᵏ` followed by the leg at `k * (n + 1)`. -/
@[reassoc]
theorem pow_asHom_comp_colimit_ι_mul_succ (k n : ℕ) :
    (t ^ k).asHom ≫ colimit.ι t.iterateDiagram (k * (n + 1)) =
      colimit.ι t.iterateDiagram (k * n) := by
  rw [Nat.mul_succ, pow_asHom_comp_colimit_ι]

/-- The action on `X[t⁻¹]` of an endomorphism `u` commuting with `t`: `t⁻ⁿ x ↦ t⁻ⁿ (u x)`. -/
def iterateColimitEnd : Submonoid.centralizer {t} →* End t.iterateColimit where
  toFun u := .of <| colimMap <| NatTrans.ofSequence (fun _ ↦ (u : End X).asHom) fun n ↦ by
    simpa using (congrArg End.asHom (Submonoid.mem_centralizer_iff.1 u.property t rfl)).symm
  map_one' := by
    ext : 1
    exact colimit.hom_ext fun n ↦ by simp
  map_mul' u v := by
    ext : 1
    exact colimit.hom_ext fun n ↦ by simp

/-- The action of `u` on `X[t⁻¹]` is `u` on each stage. -/
@[reassoc (attr := simp)]
theorem colimit_ι_iterateColimitEnd_asHom (u : Submonoid.centralizer {t}) (n : ℕ) :
    colimit.ι t.iterateDiagram n ≫ (t.iterateColimitEnd u).asHom =
      (u : End X).asHom ≫ colimit.ι t.iterateDiagram n := by
  simp [iterateColimitEnd]

/-- The action of `t` on `X[t⁻¹]` is invertible: its inverse sends `t⁻ⁿ x` to `t⁻⁽ⁿ⁺¹⁾ x`. -/
theorem isUnit_iterateColimitEnd_self :
    IsUnit (t.iterateColimitEnd ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩) := by
  rw [isUnit_iff_isIso]
  let s : t.iterateColimit ⟶ t.iterateColimit := colimit.desc t.iterateDiagram
    ⟨_, NatTrans.ofSequence (fun n ↦ colimit.ι t.iterateDiagram (n + 1)) fun n ↦ by simp⟩
  have hs (n : ℕ) : colimit.ι t.iterateDiagram n ≫ s = colimit.ι t.iterateDiagram (n + 1) := by
    simp [s]
  exact ⟨s, colimit.hom_ext fun n ↦ by simp [hs], colimit.hom_ext fun n ↦ by simp [reassoc_of% hs]⟩

/-- If `t` is nilpotent then `X[t⁻¹]` is zero. -/
theorem isZero_iterateColimit_of_isNilpotent {D : Type*} [Category* D] [Preadditive D] {X : D}
    {t : End X} [HasColimit t.iterateDiagram] (ht : IsNilpotent t) : IsZero t.iterateColimit := by
  obtain ⟨k, hk⟩ := ht
  refine (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun n ↦ ?_)
  rw [← pow_asHom_comp_colimit_ι t n k, hk]
  simp

end CategoryTheory.End
