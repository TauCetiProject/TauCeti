/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import TauCeti.Algebra.PositiveDegrees.Map

/-!
# Tropical vertex pairings

A tropical pairing transports degrees by a positive degree map and transports characters
linearly, preserving their evaluations on the corresponding spatial degrees. The character map
is defined on a chosen submodule of characters.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Basic.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
The semiring-level pairing laws and coordinate changes are adapted from
`Mei/Algebra/Lie/Logarithmic/Pairing/Composition.lean` and
`Mei/Algebra/Lie/Logarithmic/Pairing/Equiv.lean` at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` of the same project under Apache 2.0.
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.

## References

* M. Gross and B. Siebert, *From real affine geometry to complex geometry*,
  Ann. of Math. 174 (2011), arXiv:0712.2387v2.
* M. Gross, R. Pandharipande, and B. Siebert, *The tropical vertex*,
  Duke Math. J. 153 (2010), arXiv:0902.0779.
* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(i), arXiv:1503.06183v5.
-/

public section

noncomputable section

namespace TauCeti

variable {R Γ Λ Γ' Λ' : Type*} [CommSemiring R]
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']

variable {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}

/-- A positive degree map and a linear map on selected characters that preserves evaluations
on the spatial directions of allowed degrees. -/
@[ext]
structure TropicalPairing (d : PositiveDegrees Γ) (e : PositiveDegrees Γ')
    (ρ : Γ →+ Λ) (ρ' : Γ' →+ Λ') (U : Submodule R (Λ →+ R)) where
  /-- The degree map and its cutoff modulus. -/
  degreeMap : PositiveDegreeMap d e
  /-- The image character, defined linearly on the chosen submodule. -/
  characterMap : U →ₗ[R] (Λ' →+ R)
  /-- Evaluation on allowed degrees agrees before and after transport. -/
  eval_eq : ∀ (m : U) {n : Γ}, n ∈ d.monoid →
    characterMap m (ρ' (degreeMap n)) = m.val (ρ n)

namespace TropicalPairing

/-- A spatial isomorphism commuting with the degree map on allowed degrees gives a pairing
by precomposing characters with the inverse spatial map. -/
def ofSpatialEquiv (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) (U : Submodule R (Λ →+ R)) :
    TropicalPairing d e ρ ρ' U where
  degreeMap := T
  characterMap :=
    { toFun := fun m ↦ m.val.comp S.symm.toAddMonoidHom
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  eval_eq m n hn := by simp [h n hn]

/-- The spatial isomorphism leaves the chosen degree map and its cutoff modulus intact. -/
@[simp]
theorem ofSpatialEquiv_degreeMap (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) (U : Submodule R (Λ →+ R)) :
    (ofSpatialEquiv T S h U).degreeMap = T := (rfl)

/-- The target character evaluates on the inverse image of the spatial vector. -/
@[simp]
theorem ofSpatialEquiv_characterMap_apply (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) {U : Submodule R (Λ →+ R)} (m : U) (v : Λ') :
    (ofSpatialEquiv T S h U).characterMap m v = m.val (S.symm v) := (rfl)

/-- A spatial equivalence transports characters into any compatible target submodule. -/
theorem ofSpatialEquiv_characterMap_mem (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) {U : Submodule R (Λ →+ R)}
    {V : Submodule R (Λ' →+ R)} (hUV : ∀ m ∈ U, m.comp S.symm.toAddMonoidHom ∈ V)
    (m : U) : (ofSpatialEquiv T S h U).characterMap m ∈ V := by
  have he : (ofSpatialEquiv T S h U).characterMap m = m.val.comp S.symm.toAddMonoidHom := by
    ext
    simp
  rw [he]
  exact hUV m.val m.property

end TropicalPairing

end TauCeti

namespace TauCeti.TropicalPairing

section Data

variable {R Γ Λ Γ' Λ' Γ'' Λ'' : Type*} [CommSemiring R]
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']
  [AddCommMonoid Γ''] [AddCommMonoid Λ'']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {f : PositiveDegrees Γ''}
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ρ'' : Γ'' →+ Λ''}
  {U : Submodule R (Λ →+ R)} {V : Submodule R (Λ' →+ R)}

/-- The identity pairing on a selected character submodule. -/
def id (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (U : Submodule R (Λ →+ R)) :
    TropicalPairing d d ρ ρ U where
  degreeMap := PositiveDegreeMap.id d
  characterMap := U.subtype
  eval_eq m n _ := by simp

/-- The identity pairing has the identity positive degree map. -/
@[simp]
theorem id_degreeMap : (id d ρ U).degreeMap = PositiveDegreeMap.id d := (rfl)

/-- The identity pairing leaves selected characters unchanged. -/
@[simp]
theorem id_characterMap (m : U) : (id d ρ U).characterMap m = m.val := (rfl)

/-- The identity pairing keeps characters in its selected submodule. -/
theorem id_characterMap_mem (m : U) : (id d ρ U).characterMap m ∈ U := m.property

variable (p : TropicalPairing d e ρ ρ' U) (q : TropicalPairing e f ρ' ρ'' V)

/-- Compose pairings on their character domains. The cutoff modulus is
`p.degreeMap.modulus ∘ q.degreeMap.modulus`. -/
-- Expose the degree map so graded composition has the index of the composed pairing.
@[expose] def comp (q : TropicalPairing e f ρ' ρ'' V) (p : TropicalPairing d e ρ ρ' U)
    (h : ∀ m, p.characterMap m ∈ V) : TropicalPairing d f ρ ρ'' U where
  degreeMap := q.degreeMap.comp p.degreeMap
  characterMap := q.characterMap.comp (p.characterMap.codRestrict V h)
  eval_eq m n hn := by
    simpa only [LinearMap.comp_apply, LinearMap.codRestrict_apply,
      PositiveDegreeMap.comp_apply] using
      (q.eval_eq ((p.characterMap.codRestrict V h) m) (p.degreeMap.map_mem hn)).trans
        (by simpa only [LinearMap.codRestrict_apply] using p.eval_eq m hn)

/-- The degree map of a composite pairing is the composite degree map. -/
@[simp]
theorem comp_degreeMap (h : ∀ m, p.characterMap m ∈ V) :
    (q.comp p h).degreeMap = q.degreeMap.comp p.degreeMap := (rfl)

/-- The character map of a composite pairing composes the underlying character maps. -/
@[simp]
theorem comp_characterMap (h : ∀ m, p.characterMap m ∈ V) (m : U) :
    (q.comp p h).characterMap m = q.characterMap ⟨p.characterMap m, h m⟩ := (rfl)

/-- A composite pairing keeps characters in any submodule containing the second character image. -/
theorem comp_characterMap_mem {W : Submodule R (Λ'' →+ R)}
    (hp : ∀ m, p.characterMap m ∈ V) (hq : ∀ m, q.characterMap m ∈ W) (m : U) :
    (q.comp p hp).characterMap m ∈ W :=
  hq ⟨p.characterMap m, hp m⟩

/-- Left identity for pairing composition. -/
@[simp]
theorem id_comp (h : ∀ m, p.characterMap m ∈ V) : (id e ρ' V).comp p h = p := by
  apply TropicalPairing.ext
  · simp only [comp_degreeMap, id_degreeMap, PositiveDegreeMap.id_comp]
  · apply LinearMap.ext
    intro m
    simp only [comp_characterMap, id_characterMap]

/-- Right identity for pairing composition. -/
@[simp]
theorem comp_id : p.comp (id d ρ U) id_characterMap_mem = p := by
  apply TropicalPairing.ext
  · simp only [comp_degreeMap, id_degreeMap, PositiveDegreeMap.comp_id]
  · apply LinearMap.ext
    intro m
    simp only [comp_characterMap, id_characterMap]

/-- Composition of pairings is associative on compatible character domains, including cutoff
moduli. -/
theorem comp_assoc {Γ''' Λ''' : Type*} [AddCommMonoid Γ'''] [AddCommMonoid Λ''']
    {g : PositiveDegrees Γ'''} {ρ''' : Γ''' →+ Λ'''} {W : Submodule R (Λ'' →+ R)}
    (r : TropicalPairing f g ρ'' ρ''' W)
    (hp : ∀ m, p.characterMap m ∈ V) (hq : ∀ m, q.characterMap m ∈ W) :
    (r.comp q hq).comp p hp = r.comp (q.comp p hp) (p.comp_characterMap_mem q hp hq) := by
  apply TropicalPairing.ext
  · simp only [comp_degreeMap, PositiveDegreeMap.comp_assoc]
  · apply LinearMap.ext
    intro m
    simp only [comp_characterMap]

end Data

section Coordinates

variable {R Γ Γ' Λ Λ' : Type*} [AddCommMonoid Γ] [AddCommMonoid Γ']
  [AddCommMonoid Λ] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}
  (T : Γ ≃+ Γ') (S : Λ ≃+ Λ')
  (h : d.monoid.map T ≤ e.monoid)
  (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n))

variable [CommSemiring R] {U : Submodule R (Λ →+ R)} {V : Submodule R (Λ' →+ R)}
  (hUV : ∀ m ∈ U, m.comp S.symm.toAddMonoidHom ∈ V)

/-- The pairing induced by compatible isomorphisms of the degree and tangent lattices. -/
def ofCoordinateEquiv (h : d.monoid.map T ≤ e.monoid)
    (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n))
    (U : Submodule R (Λ →+ R)) : TropicalPairing d e ρ ρ' U :=
  ofSpatialEquiv (PositiveDegreeMap.ofAddEquiv T h) S
    (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U

/-- The degree map is `PositiveDegreeMap.ofAddEquiv T h` with its canonical cutoff modulus. -/
@[simp]
theorem ofCoordinateEquiv_degreeMap (U : Submodule R (Λ →+ R)) :
    (ofCoordinateEquiv T S h hρ U).degreeMap = PositiveDegreeMap.ofAddEquiv T h := by
  rw [ofCoordinateEquiv, ofSpatialEquiv_degreeMap]

/-- The transported character evaluates at `v` as `m (S.symm v)`. -/
@[simp]
theorem ofCoordinateEquiv_characterMap_apply (m : U) (v : Λ') :
    (ofCoordinateEquiv T S h hρ U).characterMap m v = m.val (S.symm v) := by
  rw [ofCoordinateEquiv, ofSpatialEquiv_characterMap_apply]

include hUV in
/-- Transport along inverse tangent coordinates preserves a compatible character submodule. -/
theorem ofCoordinateEquiv_characterMap_mem (m : U) :
    (ofCoordinateEquiv T S h hρ U).characterMap m ∈ V := by
  unfold ofCoordinateEquiv
  exact ofSpatialEquiv_characterMap_mem _ S _ hUV m

end Coordinates

end TauCeti.TropicalPairing
