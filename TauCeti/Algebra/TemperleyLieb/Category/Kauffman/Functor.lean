/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.BraidedFunctor
public import TauCeti.Algebra.TemperleyLieb.Category.Kauffman.Braiding

/-!
# Braided functors for the Kauffman braiding

Let `F` be a linear monoidal functor from the Temperley–Lieb category at
`δ = TauCeti.TemperleyLieb.jonesDelta A` to a braided category, which sends the self-duality of one
strand to a self-duality of `V`. If the braiding of `V` with itself is the Kauffman crossing
`A • 𝟙 + A⁻¹ • (ε ≫ η)` of `V`, then `F` is braided for the Kauffman braiding
(`TauCeti.TLCat.kauffmanBraidedOfSendsSelfDuality`).
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace TauCeti.TLCat

open TemperleyLieb

universe w v u

variable {R : Type w} [CommRing R] {δ : R} {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear R D] [BraidedCategory D]
  {F : TLCat R δ ⥤ D} [F.Monoidal] [F.Additive] [F.Linear R] {V : D} [ExactPairing V V]
  {e : F.obj (of 1) ≅ V}

/-- **A functor is braided for the Kauffman braiding** of the Temperley–Lieb category if it sends
the self-duality of one strand to one of `V`, and the braiding of `V` with itself is the Kauffman
crossing of `V`. -/
@[implicit_reducible]
noncomputable def kauffmanBraidedOfSendsSelfDuality {A : Rˣ} (hA : δ = jonesDelta A)
    (he : SendsSelfDuality F V e) (hV : (β_ V V).hom = kauffmanCrossing V A) :
    letI := A.kauffmanBraiding hA
    F.Braided :=
  letI := A.kauffmanBraiding hA
  braidedOfOne <| by
    rw [Units.kauffmanBraiding_one_one_eq_kauffmanCrossing, he.μ_comp_map_kauffmanCrossing, ← hV,
      BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
      id_tensorHom_id, Category.id_comp]

-- High priority: `braidedOfOne_toMonoidal` applies too, but only where the definition is visible.
/-- The monoidal structure of `kauffmanBraidedOfSendsSelfDuality` is the given one. -/
@[simp high]
theorem kauffmanBraidedOfSendsSelfDuality_toMonoidal {A : Rˣ} (hA : δ = jonesDelta A)
    (he : SendsSelfDuality F V e) (hV : (β_ V V).hom = kauffmanCrossing V A) :
    letI := A.kauffmanBraiding hA
    (kauffmanBraidedOfSendsSelfDuality hA he hV).toMonoidal = ‹F.Monoidal› := (rfl)

end TauCeti.TLCat
