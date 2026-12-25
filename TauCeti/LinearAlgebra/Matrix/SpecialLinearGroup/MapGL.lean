/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Base change of special linear matrices into the general linear group

For an `R`-algebra `S`, the image in `GL(n, S)` of `g ∈ SL(n, R)` is also the image of its base
change `map (algebraMap R S) g ∈ SL(n, S)` (`Matrix.SpecialLinearGroup.mapGL_map_algebraMap`).

Let `ρ : G →* GL(n, k)` be a homomorphism, `f : k →+* S` a change of coefficients and
`Q ∈ GL(n, S)`. We compare the image of `ρ`, after `f` and conjugation by `Q`, with that of
`SL(n, R)` in `GL(n, S)`. For instance, `ρ` may be a residual Galois representation whose image is
conjugate to `SL(2, 𝔽_p)` over an algebraic closure of `k`.

* `Matrix.SpecialLinearGroup.exists_innerAut_map_eq_of_range_mapGL_le`: if the conjugated image
  contains that of `SL(n, R)`, every matrix of `SL(n, R)` is of the form `Q f(ρ g) Q⁻¹` over `S`.
* `TauCeti.natCard_range_eq_of_range_eq_range_mapGL`: if the two images are equal and
  `R → S` and `f` are injective, the image of `ρ` has the order of `SL(n, R)`.
-/

public section

namespace Matrix.SpecialLinearGroup

/-- The scalar extension of a special linear matrix over the same ring is its general linear
image. -/
theorem mapGL_self_eq_toGL {n A : Type*} [Fintype n] [DecidableEq n]
    [CommRing A] (g : SpecialLinearGroup n A) :
    Matrix.SpecialLinearGroup.mapGL A g = Matrix.SpecialLinearGroup.toGL g := by
  ext i j
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Algebra R S]

/-- The base change of `g ∈ SL(n, R)` to `SL(n, S)` has the image of `g` in `GL(n, S)`. -/
theorem mapGL_map_algebraMap (g : SpecialLinearGroup n R) :
    mapGL S (map (algebraMap R S) g) = mapGL S g := by
  ext i j
  simp [mapGL_coe_matrix]

/-- If the image of `ρ`, after `f` and conjugation by `Q`, contains that of `SL(n, R)`, then every
matrix of `SL(n, R)` is of the form `Q f(ρ g) Q⁻¹` over `S`. -/
theorem exists_innerAut_map_eq_of_range_mapGL_le {k G : Type*} [CommRing k] [Group G]
    {ρ : G →* GL n k} {f : k →+* S} {Q : GL n S}
    (hρ : (mapGL S : SpecialLinearGroup n R →* GL n S).range ≤
      ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range)
    (s : SpecialLinearGroup n R) :
    ∃ g, GeneralLinearGroup.innerAut Q ((ρ g : Matrix n n k).map f) =
      (s : Matrix n n R).map (algebraMap R S) := by
  obtain ⟨g, hg⟩ := hρ ⟨s, rfl⟩
  refine ⟨g, Eq.trans ?_ ((congrArg Units.val hg).trans (mapGL_coe_matrix s))⟩
  simp [GeneralLinearGroup.innerAut_apply]

end Matrix.SpecialLinearGroup

namespace TauCeti

open Matrix SpecialLinearGroup

/-- **An image conjugate to `SL(n, R)` has its order.** If `R → S` and `f : k →+* S` are injective
and the image of `ρ`, after `f` and conjugation by `Q`, is that of `SL(n, R)`, then the image of
`ρ` has `|SL(n, R)|` elements. -/
theorem natCard_range_eq_of_range_eq_range_mapGL {n R S k G : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] [Algebra R S] [FaithfulSMul R S] [CommRing k] [Group G]
    {ρ : G →* GL n k} {f : k →+* S} {Q : GL n S} (hf : Function.Injective f)
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (mapGL S : SpecialLinearGroup n R →* GL n S).range) :
    Nat.card ρ.range = Nat.card (SpecialLinearGroup n R) := by
  have hφ : Function.Injective ((MulAut.conj Q).toMonoidHom.comp (GeneralLinearGroup.map f)) :=
    (MulAut.conj Q).injective.comp (GeneralLinearGroup.map_injective hf)
  rw [← Subgroup.card_map_of_injective hφ, ← MonoidHom.range_comp, MonoidHom.comp_assoc, hρ,
    ← Nat.card_congr (MonoidHom.ofInjective mapGL_injective).toEquiv]

end TauCeti
