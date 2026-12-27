/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Functoriality
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.SimpleGenerators

/-!
# Kostant forms over the full cocharacter lattice are functorial in the Cartan datum

Let `φ : D → D'` be a morphism of Cartan data identified with finite root data with bases, for
instance the map of cocharacter lattices of a central isogeny. The induced map of rational
enveloping algebras of the Chevalley Lie algebras restricts to a homomorphism of bialgebras over `ℤ`
from the Kostant form of all root vectors and the full lattice `Y` to that of all root vectors and
the full lattice `Y'`. It preserves the divided powers of the root vectors of the simple roots and
their negatives, and sends `binom(H_y, n)` to `binom(H_(φ y), n)`.

The map need not be surjective. For `SL₂ → PGL₂` the lattice `Y = ℤ h` is a subgroup of index two in
`Y' = ℤ ω`, with `h = 2 ω`, and `H_ω` is not in the image.

A bialgebra homomorphism of Hopf algebras commutes with the antipodes
(`BialgHomClass.map_antipode`), so this is not stated separately.

## Main definitions

* `TauCeti.CartanDatum.Hom.kostantFormMap`: the homomorphism of bialgebras.

## Main results

* `TauCeti.CartanDatum.Hom.coe_kostantFormMap_apply`: it restricts the map of enveloping algebras.
* `TauCeti.CartanDatum.Hom.map_dividedPower_root`,
  `TauCeti.CartanDatum.Hom.map_dividedPower_root_reflectionPerm`,
  `TauCeti.CartanDatum.Hom.map_choose_cartan`: the values of the latter on the generators.
* `TauCeti.CartanDatum.Hom.kostantFormMap_id`, `TauCeti.CartanDatum.Hom.kostantFormMap_comp`:
  functoriality.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.12.
* G. Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
  algebras*, J. Amer. Math. Soc. 3 (1990), §6.7, for the comparison with the integral form at
  `v = 1`.
-/

public section

open _root_.Module RootPairing TauCeti.Associative
open scoped TensorProduct

attribute [local instance] TauCeti.moduleNNRat

namespace TauCeti.CartanDatum.Hom

variable {ι κ κ' κ'' X Y X' Y' X'' Y'' J J' J'' : Type*} [Finite κ] [Finite κ'] [Finite κ'']
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X'']
  [AddCommGroup Y''] [Module.Finite ℤ Y]
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} {D'' : CartanDatum ι X'' Y''}
  {P : RootDatum κ X Y} {P' : RootDatum κ' X' Y'} {P'' : RootDatum κ'' X'' Y''}
  {b : P.Base} {b' : P'.Base} {b'' : P''.Base} (ψ : D'.Hom D'') (φ : D.Hom D')
  (σ : D.BaseEquiv b) (σ' : D'.BaseEquiv b') (σ'' : D''.BaseEquiv b'')
  (c : P.ChevalleyConstants) (c' : P'.ChevalleyConstants) (c'' : P''.ChevalleyConstants)
  (bY : Basis J ℤ Y) (bY' : Basis J' ℤ Y') (bY'' : Basis J'' ℤ Y'')

local notation "ιU" => _root_.UniversalEnvelopingAlgebra.ι ℚ
-- The root vectors and the Cartan vectors of a basis of the lattice, in the rational Lie algebra.
local notation "E[" c "]" => (fun k ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c k)
local notation "H[" c ", " bY "]" => (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (bY j))

/-- The map of enveloping algebras preserves the divided powers of the simple root vectors. -/
theorem map_dividedPower_root (i : ι) (n : ℕ) :
    UniversalEnvelopingAlgebra.map ℚ (φ.chevalleyMap σ σ' c c' ℚ)
        (dividedPower n (ιU (1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i)))) =
      dividedPower n (ιU (1 ⊗ₜ ChevalleyLieAlgebra.root c' (σ' i))) := by
  rw [map_dividedPower, UniversalEnvelopingAlgebra.map_ι, chevalleyMap_root]

/-- The map of enveloping algebras preserves the divided powers of the root vectors of the negatives
of the simple roots. -/
theorem map_dividedPower_root_reflectionPerm (i : ι) (n : ℕ) :
    UniversalEnvelopingAlgebra.map ℚ (φ.chevalleyMap σ σ' c c' ℚ)
        (dividedPower n (ιU (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))))) =
      dividedPower n (ιU (1 ⊗ₜ ChevalleyLieAlgebra.root c' (P'.reflectionPerm (σ' i) (σ' i)))) := by
  rw [map_dividedPower, UniversalEnvelopingAlgebra.map_ι, chevalleyMap_root_reflectionPerm]

/-- The map of enveloping algebras sends `binom(H_y, n)` to `binom(H_(φ y), n)`. -/
theorem map_choose_cartan (y : Y) (n : ℕ) :
    UniversalEnvelopingAlgebra.map ℚ (φ.chevalleyMap σ σ' c c' ℚ)
        (Ring.choose (ιU (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y)) n) =
      Ring.choose (ιU (1 ⊗ₜ ChevalleyLieAlgebra.cartan c' (φ.toLinearMap y))) n := by
  rw [Ring.map_choose, UniversalEnvelopingAlgebra.map_ι, chevalleyMap_cartan]

/-- The images of the root vectors and of the Cartan vectors generate a Kostant form contained in
the Kostant form of the target. -/
theorem kostantForm_chevalleyMap_le :
    UniversalEnvelopingAlgebra.kostantForm (fun k ↦ φ.chevalleyMap σ σ' c c' ℚ (E[c] k))
        (fun j ↦ φ.chevalleyMap σ σ' c c' ℚ (H[c, bY] j)) ≤
      UniversalEnvelopingAlgebra.kostantForm E[c'] H[c', bY'] := by
  rw [← UniversalEnvelopingAlgebra.map_kostantForm,
    ← ChevalleyLieAlgebra.kostantForm_simple_eq_kostantForm c b,
    UniversalEnvelopingAlgebra.map_kostantForm, UniversalEnvelopingAlgebra.kostantForm_le_iff]
  refine ⟨?_, fun j n ↦ ?_⟩
  · rintro (i | i) n <;> obtain ⟨i, rfl⟩ := σ.surjective i
    · simpa using UniversalEnvelopingAlgebra.dividedPower_mem_kostantForm E[c'] H[c', bY'] (σ' i) n
    · simpa using UniversalEnvelopingAlgebra.dividedPower_mem_kostantForm E[c'] H[c', bY']
        (P'.reflectionPerm (σ' i) (σ' i)) n
  · simpa using ChevalleyLieAlgebra.ringChoose_cartan_mem_kostantForm c' bY'
      (φ.toLinearMap (bY j)) n

/-- **The homomorphism of Kostant forms of a morphism of Cartan data**, over the full cocharacter
lattices, as a homomorphism of bialgebras over `ℤ`. -/
noncomputable def kostantFormMap :
    UniversalEnvelopingAlgebra.kostantForm E[c] H[c, bY] →ₐc[ℤ]
      UniversalEnvelopingAlgebra.kostantForm E[c'] H[c', bY'] :=
  (UniversalEnvelopingAlgebra.kostantFormInclusion _ _
    (φ.kostantForm_chevalleyMap_le σ σ' c c' bY bY')).comp
    (UniversalEnvelopingAlgebra.kostantFormMap (φ.chevalleyMap σ σ' c c' ℚ) E[c] H[c, bY])

/-- The homomorphism of Kostant forms restricts the map of enveloping algebras. -/
@[simp]
theorem coe_kostantFormMap_apply (x : UniversalEnvelopingAlgebra.kostantForm E[c] H[c, bY]) :
    (φ.kostantFormMap σ σ' c c' bY bY' x :
        _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c')) =
      UniversalEnvelopingAlgebra.map ℚ (φ.chevalleyMap σ σ' c c' ℚ) x := by
  rw [kostantFormMap, BialgHom.comp_apply,
    UniversalEnvelopingAlgebra.coe_kostantFormInclusion_apply,
    UniversalEnvelopingAlgebra.coe_kostantFormMap_apply]

@[simp]
theorem kostantFormMap_id :
    (Hom.id D).kostantFormMap σ σ c c bY bY =
      BialgHom.id ℤ (UniversalEnvelopingAlgebra.kostantForm E[c] H[c, bY]) :=
  BialgHom.ext fun x ↦ Subtype.ext <| by
    rw [coe_kostantFormMap_apply, chevalleyMap_id, UniversalEnvelopingAlgebra.map_id,
      AlgHom.id_apply, BialgHom.id_apply]

theorem kostantFormMap_comp [Module.Finite ℤ Y'] :
    (ψ.comp φ).kostantFormMap σ σ'' c c'' bY bY'' =
      (ψ.kostantFormMap σ' σ'' c' c'' bY' bY'').comp (φ.kostantFormMap σ σ' c c' bY bY') :=
  BialgHom.ext fun x ↦ Subtype.ext <| by
    rw [BialgHom.comp_apply, coe_kostantFormMap_apply, coe_kostantFormMap_apply,
      coe_kostantFormMap_apply, ψ.chevalleyMap_comp φ σ σ' σ'' c c' c'' ℚ,
      UniversalEnvelopingAlgebra.map_comp, AlgHom.comp_apply]

end TauCeti.CartanDatum.Hom
