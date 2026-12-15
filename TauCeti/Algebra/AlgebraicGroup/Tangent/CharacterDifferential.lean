/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Characters
public import TauCeti.RingTheory.Kaehler.Section

import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# The character differential of a finite locally free group

Let `H = Spec A` be a finite locally free commutative group over a commutative ring `R`, so that
`A` is a finite projective, commutative and cocommutative Hopf `R`-algebra. The coordinate algebra
of the Cartier dual `H^D` is the convolution dual `A^∨` of `A`, and an `R`-point `x : A →ₐ[R] R`
of `H` is a group-like element `g_x` of `A^∨`, that is, a character of `H^D`. The
*character differential*, or finite-level Hodge–Tate map,
`α_H : H(R) → ω_{H^D}` sends `x` to the pullback `x^*(dt/t)` of the invariant differential of
`𝔾_m` along this character. On coordinate algebras, `α_H(x)` is the class of `g_x - 1` in the
augmentation cotangent space `ω_{H^D} = I/I²` of `A^∨`.

The character differential is additive in `x` and natural in `H`. For a finite diagonalizable
group such as `μ_n`, whose Cartier dual is constant and hence étale, it vanishes. For a finite
constant group, the character differential of an element `g` is the class of `[g] - 1` in the
cotangent space of the group algebra, so a generator of a cyclic group such as `ℤ/n` gives a
generator of `ω_{μ_n}`.

Its linearisation `R ⊗ H(R) → ω_{H^D}` is
`(characterDifferential R A).toIntLinearMap.liftBaseChange R`, with image the span of the image
of `α_H` (`LinearMap.range_liftBaseChange`).

## Main declarations

* `TauCeti.Bialgebra.characterDifferential`: the character differential `α_H : H(R) → ω_{H^D}`.
* `TauCeti.Bialgebra.characterDifferential_comp`: naturality, `α_{H'}(f x) = (f^D)^* α_H(x)`.
* `TauCeti.Bialgebra.characterDifferential_monoidAlgebra`: the character differential of a finite
  diagonalizable group vanishes.
* `TauCeti.Bialgebra.span_range_cotangentMap_single_one_eq_top`: the classes `[g] - 1` span the
  cotangent space of a commutative monoid algebra.
* `TauCeti.Bialgebra.monoidAlgebraCotangentHom`: the additive map `g ↦ [[g] - 1]` into the
  cotangent space of a commutative monoid algebra.
* `TauCeti.Bialgebra.characterDifferential_toPoints`,
  `TauCeti.Bialgebra.span_singleton_characterDifferential_toPoints_eq_top_of_forall_mem_zpowers`:
  for a finite constant group, a point `g` maps to the class of `[g] - 1`, and a generator of a
  cyclic group spans `ω_{H^D}`.

## References

* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), 1–39, §9.2, Définition 17.
* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Cambridge J. Math. 1 (2013),
  145–237, §5.1.
-/

public section

open Coalgebra

namespace TauCeti.Bialgebra

section CharacterDifferential

variable (R : Type*) [CommRing R]
variable (A : Type*) [Semiring A] [_root_.Bialgebra R A] [IsCocomm R A]
  [Module.Finite R A] [Module.Projective R A]

/-- **The character differential** `α_H : H(R) → ω_{H^D}`, for `H = Spec A`. An `R`-point `x` of
`H` is a group-like element `g_x` of the convolution dual `A^∨`, the coordinate algebra of the
Cartier dual `H^D` (`TauCeti.ConvolutionDual.algHomMulEquivGroupLike`), and `α_H(x)` is the class
of `g_x - 1` in the augmentation cotangent space `ω_{H^D}` of `A^∨`. It is additive for the group
law of `H(R)`, which is convolution of points. -/
noncomputable def characterDifferential :
    Additive (WithConv (A →ₐ[R] R)) →+ CotangentSpace R (ConvolutionDual R A) :=
  (groupLikeCotangentHom R (ConvolutionDual R A)).comp
    (ConvolutionDual.algHomMulEquivGroupLike R A).toAdditive.toAddMonoidHom

/-- The character differential of a point `x` is the cotangent class of `x`, viewed as a
group-like element of the convolution dual. -/
@[simp]
theorem characterDifferential_ofMul (x : WithConv (A →ₐ[R] R)) :
    characterDifferential R A (Additive.ofMul x) =
      cotangentMap R (ConvolutionDual R A) (WithConv.toConv x.ofConv.toLinearMap) := by
  simp [characterDifferential]

/-- The image of the character differential is the set of cotangent classes of group-like
elements of the convolution dual. -/
theorem range_characterDifferential :
    Set.range (characterDifferential R A) =
      Set.range fun g : GroupLike R (ConvolutionDual R A) ↦
        cotangentMap R (ConvolutionDual R A) g.val := by
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨ConvolutionDual.algHomMulEquivGroupLike R A x.toMul, ?_⟩
    dsimp only
    rw [ConvolutionDual.val_algHomMulEquivGroupLike, ← characterDifferential_ofMul, ofMul_toMul]
  · rintro ⟨g, rfl⟩
    refine ⟨Additive.ofMul ((ConvolutionDual.algHomMulEquivGroupLike R A).symm g), ?_⟩
    rw [characterDifferential_ofMul, ← ConvolutionDual.val_algHomMulEquivGroupLike,
      MulEquiv.apply_symm_apply]

variable {R A} {A' : Type*} [Semiring A'] [_root_.Bialgebra R A'] [IsCocomm R A']
  [Module.Finite R A'] [Module.Projective R A']

/-- **Naturality of the character differential.** A homomorphism `f : H → H'` of finite locally
free groups, given on coordinate algebras by `φ : A' → A`, has Cartier dual `f^D : H'^D → H^D`,
given on coordinate algebras by `ConvolutionDual.map R φ : A^∨ → A'^∨`. Then
`α_{H'}(f x) = (f^D)^* α_H(x)` in `ω_{H'^D}`. -/
theorem characterDifferential_comp (φ : A' →ₐc[R] A) (x : A →ₐ[R] R) :
    characterDifferential R A' (Additive.ofMul (WithConv.toConv (x.comp (φ : A' →ₐ[R] A)))) =
      cotangentSpaceMap (ConvolutionDual.map R φ)
        (characterDifferential R A (Additive.ofMul (WithConv.toConv x))) := by
  rw [characterDifferential_ofMul, characterDifferential_ofMul, cotangentSpaceMap_cotangentMap]
  congr 1
  apply WithConv.ofConv_injective
  ext a
  simp

end CharacterDifferential

section Examples

variable (R : Type*) [CommRing R] (G : Type*) [Finite G]

/-- **The character differential of a finite diagonalizable group vanishes.** For `H = D(G)`, with
coordinate algebra the group algebra `R[G]` (for instance `μ_n`, with `G = ℤ/n`), the Cartier dual
is the constant group `G`, which is étale, so `ω_{H^D} = 0`. The statement holds for every finite
monoid `G`. -/
@[simp]
theorem characterDifferential_monoidAlgebra [Monoid G] :
    characterDifferential R (MonoidAlgebra R G) = 0 := by
  ext x
  exact Subsingleton.elim (α := CotangentSpace R (ConstantGroup.coordinateRing R G)) _ _

/-- **The character differential of a finite constant group.** For the constant group `G`, the
Cartier dual is the diagonalizable group `D(G)` with coordinate algebra `R[G]`, identified with the
double dual by `ConvolutionDual.evalBialgEquiv`. Under this identification the point `g` has
character differential the class of `[g] - 1` in `ω_{D(G)}`. The statement holds for every finite
commutative monoid `G`. -/
theorem characterDifferential_toPoints [CommMonoid G] (g : G) :
    characterDifferential R (ConstantGroup.coordinateRing R G)
        (Additive.ofMul (ConstantGroup.toPoints R G g)) =
      (ConvolutionDual.evalBialgEquiv R (MonoidAlgebra R G)).cotangentSpaceEquiv
        (cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.of R G g)) := by
  classical
  rw [characterDifferential_ofMul, BialgEquiv.cotangentSpaceEquiv_cotangentMap]
  congr 1
  apply WithConv.ofConv_injective
  ext f
  simp

/-- **The classes `[g] - 1` span the cotangent space of a monoid algebra.** For a commutative
monoid `G`, the cotangent space at the identity of `R[G]` is spanned by the classes of the
standard basis elements `[g]`. -/
theorem span_range_cotangentMap_single_one_eq_top (G : Type*) [CommMonoid G] :
    Submodule.span R (Set.range fun h : G ↦
      cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single h 1)) = ⊤ := by
  rw [eq_top_iff]
  rintro c -
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R (MonoidAlgebra R G) c
  induction a using MonoidAlgebra.induction_on with
  | of h => exact Submodule.subset_span ⟨h, rfl⟩
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | smul r a ha => simpa only [map_smul] using Submodule.smul_mem _ r ha

/-- The additive map `g ↦ [[g] - 1]` from a commutative monoid `G` to the cotangent space of its
monoid algebra: `groupLikeCotangentHom` on the standard basis elements. -/
noncomputable def monoidAlgebraCotangentHom (G : Type*) [CommMonoid G] :
    Additive G →+ CotangentSpace R (MonoidAlgebra R G) :=
  (groupLikeCotangentHom R (MonoidAlgebra R G)).comp (MonoidAlgebra.groupLikeOf R G).toAdditive

/-- `monoidAlgebraCotangentHom` sends `g` to the class of `[g] - 1`. -/
@[simp]
theorem monoidAlgebraCotangentHom_apply {G : Type*} [CommMonoid G] (g : Additive G) :
    monoidAlgebraCotangentHom R G g =
      cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single g.toMul 1) := by
  simp [monoidAlgebraCotangentHom]

/-- **A generator of a cyclic group spans the cotangent space of its group algebra.** If `g`
generates the commutative group `G`, the class of `[g] - 1` spans the cotangent space of `R[G]`:
for `μ_n`, the class of `t - 1` generates `ω_{μ_n}`. -/
theorem span_singleton_cotangentMap_single_one_eq_top_of_forall_mem_zpowers {G : Type*}
    [CommGroup G] (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    Submodule.span R {cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single g 1)} = ⊤ := by
  have hF (h : G) : monoidAlgebraCotangentHom R G (Additive.ofMul h) =
      cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single h 1) :=
    monoidAlgebraCotangentHom_apply R _
  rw [eq_top_iff, ← span_range_cotangentMap_single_one_eq_top R G, Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg h)
  dsimp only
  rw [← hF (g ^ k), ofMul_zpow, map_zsmul, hF]
  exact Submodule.smul_of_tower_mem _ k (Submodule.mem_span_singleton_self _)

/-- **A generator of a finite cyclic constant group spans `ω_{H^D}`.** For the constant group
`ℤ/n`, the character differential of `1` generates the conormal module `ω_{μ_n}` of its Cartier
dual. -/
theorem span_singleton_characterDifferential_toPoints_eq_top_of_forall_mem_zpowers [CommGroup G]
    (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    Submodule.span R {(characterDifferential R (ConstantGroup.coordinateRing R G)
      (Additive.ofMul (ConstantGroup.toPoints R G g)))} = ⊤ := by
  rw [characterDifferential_toPoints, MonoidAlgebra.of_apply, Submodule.span_singleton_eq_top_iff]
  intro c
  let e : CotangentSpace R (MonoidAlgebra R G) ≃ₗ[R]
      CotangentSpace R (ConvolutionDual R (ConstantGroup.coordinateRing R G)) :=
    (ConvolutionDual.evalBialgEquiv R (MonoidAlgebra R G)).cotangentSpaceEquiv
  obtain ⟨r, hr⟩ := (Submodule.span_singleton_eq_top_iff R _).mp
    (span_singleton_cotangentMap_single_one_eq_top_of_forall_mem_zpowers R g hg) (e.symm c)
  exact ⟨r, by rw [← map_smul, hr, LinearEquiv.apply_symm_apply]⟩

end Examples

end TauCeti.Bialgebra
