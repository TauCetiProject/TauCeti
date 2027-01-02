/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Restriction
public import TauCeti.Algebra.PositiveDegrees.Map

/-!
# Maps of logarithmic fields along a positive degree map

Let `T` be a positive degree map and let `c n` be additive maps from the restricted characters of
degree `n` to the characters of degree `T n`, possibly over another coefficient ring. Then
`TauCeti.TropicalVertex.mapAddHom` sends the homogeneous field of degree `n` and character `m` to
the field of degree `T n` and character `c n m`. It preserves the logarithmic bracket when the
maps `c n` preserve brackets of characters of positive degrees.

The construction is adapted from that of the graded Lie map of a pairing in
[Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Basic.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

namespace TauCeti.TropicalVertex

variable {R Γ Λ Γ' Λ' : Type*}
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}

variable [CommRing R] {U : Submodule R (Λ →+ R)} {R' : Type*} [CommRing R'] [DecidableEq Γ]
  (T : PositiveDegreeMap d e) (c : ∀ n, restrictedCharacters d ρ U n →+ characters e ρ' R' (T n))

/-- The additive map of logarithmic fields along a positive degree map `T`, sending the field of
degree `n` and character `m` to the field of degree `T n` with character `c n m`. -/
def mapAddHom : characterSubalgebra d ρ U →+ tropicalVertexLieAlgebra R' e ρ' :=
  let component (n : Γ) : restrictedGrading d ρ U n →+ restrictedCharacters d ρ U n :=
    ((characterComponent d ρ U n).comp (restrictedGrading d ρ U n).subtype).toAddMonoidHom
  (DirectSum.toAddMonoid fun n ↦ (single e ρ' (T n)).toAddMonoidHom.comp
      ((c n).comp (component n))).comp
    (DirectSum.decomposeAddEquiv (restrictedGrading d ρ U)).toAddMonoidHom

/-- A single field maps to the field of the image degree and the image character. -/
@[simp]
theorem mapAddHom_restrictedSingle (n : Γ) (m : restrictedCharacters d ρ U n) :
    mapAddHom T c (restrictedSingle d ρ U n m) = single e ρ' (T n) (c n m) := by
  have hm : restrictedSingle d ρ U n m ∈ restrictedGrading d ρ U n :=
    (mem_restrictedGrading_iff d ρ U).mpr ⟨m, rfl⟩
  simp only [mapAddHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    DirectSum.decomposeAddEquiv_apply, DirectSum.decompose_of_mem _ hm, DirectSum.toAddMonoid_of,
    LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, Submodule.subtype_apply,
    characterComponent_restrictedSingle]

/-- If the character maps carry brackets of characters of positive degrees to brackets, the
induced map of fields preserves the Lie bracket. -/
theorem mapAddHom_lie
    (hc : ∀ {n j : Γ}, n ∈ d.monoid → j ∈ d.monoid →
      ∀ (m : restrictedCharacters d ρ U n) (a : restrictedCharacters d ρ U j),
        (c (n + j) ⟨⟨bracketCharacter ρ n j m.val.val a.val.val,
            bracketCharacter_mem d ρ m.val.property a.val.property⟩,
            bracketCharacter_mem_restrictedCharacters d ρ U m.property a.property⟩).val =
          bracketCharacter ρ' (T n) (T j) (c n m).val (c j a).val)
    (x y : characterSubalgebra d ρ U) :
    mapAddHom T c ⁅x, y⁆ = ⁅mapAddHom T c x, mapAddHom T c y⁆ := by
  induction x using characterSubalgebra_induction_on with
  | zero => simp
  | add x x' hx hx' => simp [add_lie, hx, hx']
  | single n m =>
    induction y using characterSubalgebra_induction_on with
    | zero => simp
    | add y y' hy hy' => simp [lie_add, hy, hy']
    | single j a =>
      by_cases hn : n ∈ d.monoid
      swap
      · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hn) m]
      by_cases hj : j ∈ d.monoid
      swap
      · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hj) a]
      rw [lie_restrictedSingle_restrictedSingle, mapAddHom_restrictedSingle,
        mapAddHom_restrictedSingle, mapAddHom_restrictedSingle, lie_single_single]
      exact single_congr e ρ' (T.map_add n j) (hc hn hj m a)

end TauCeti.TropicalVertex
