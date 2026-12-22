/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Category.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Equiv

/-!
# Fan equivalences as isomorphisms of bundled fans

A fan equivalence gives an isomorphism in `TauCeti.Toric.FanCat`, compatibly with identities,
inverses and composition of fan equivalences.

## Main definitions and results

* `TauCeti.Toric.FanEquiv.toIso`: the isomorphism of bundled fans given by a fan equivalence.
* `TauCeti.Toric.FanEquiv.toIso_refl`, `TauCeti.Toric.FanEquiv.toIso_symm` and
  `TauCeti.Toric.FanEquiv.toIso_trans`: compatibility with the operations on fan equivalences.

## References

The equivalence-to-isomorphism interface follows `LieEquiv.toLieAlgCatIso` in
`TauCeti.Algebra.Category.LieAlgCat.Basic`.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.Toric

namespace FanEquiv

variable {N N' N'' : Type u} {V V' V'' : Type v} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup N''] [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V''] [Module ℝ V]
  [Module ℝ V'] [Module ℝ V''] {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {Φ : Fan i} {Ψ : Fan i'} {Ω : Fan i''}

/-- A fan equivalence gives an isomorphism of bundled fans. -/
def toIso (e : FanEquiv Φ Ψ) : FanCat.of Φ ≅ FanCat.of Ψ where
  hom := FanCat.ofHom e.toFanHom
  inv := FanCat.ofHom e.symm.toFanHom
  hom_inv_id := FanCat.hom_ext <| by simp [← toFanHom_trans]
  inv_hom_id := FanCat.hom_ext <| by simp [← toFanHom_trans]

/-- The forward morphism of the isomorphism of a fan equivalence is its fan morphism. -/
@[simp]
theorem toIso_hom_hom (e : FanEquiv Φ Ψ) : e.toIso.hom.hom = e.toFanHom :=
  FanCat.hom_ofHom _

/-- The inverse morphism of the isomorphism of a fan equivalence is the inverse fan morphism. -/
@[simp]
theorem toIso_inv_hom (e : FanEquiv Φ Ψ) : e.toIso.inv.hom = e.symm.toFanHom :=
  FanCat.hom_ofHom _

/-- The identity fan equivalence gives the identity isomorphism. -/
@[simp]
theorem toIso_refl (Φ : Fan i) : (FanEquiv.refl Φ).toIso = Iso.refl (FanCat.of Φ) :=
  Iso.ext <| FanCat.hom_ext <| by simp

/-- The inverse fan equivalence gives the inverse isomorphism. -/
@[simp]
theorem toIso_symm (e : FanEquiv Φ Ψ) : e.symm.toIso = e.toIso.symm :=
  Iso.ext <| FanCat.hom_ext <| by simp

/-- A composite fan equivalence gives the composite isomorphism. -/
@[simp]
theorem toIso_trans (e : FanEquiv Φ Ψ) (e' : FanEquiv Ψ Ω) :
    (e.trans e').toIso = e.toIso ≪≫ e'.toIso :=
  Iso.ext <| FanCat.hom_ext <| by simp

end FanEquiv

end TauCeti.Toric
