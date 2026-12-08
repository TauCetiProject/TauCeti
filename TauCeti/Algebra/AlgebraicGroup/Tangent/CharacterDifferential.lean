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

* `TauCeti.Bialgebra.groupLikeCotangentHom`: the additive map `g ↦ [g - 1]` from group-like
  elements to the augmentation cotangent space.
* `TauCeti.Bialgebra.characterDifferential`: the character differential `α_H : H(R) → ω_{H^D}`.
* `TauCeti.Bialgebra.characterDifferential_comp`: naturality, `α_{H'}(f x) = (f^D)^* α_H(x)`.
* `TauCeti.Bialgebra.characterDifferential_monoidAlgebra`: the character differential of a finite
  diagonalizable group vanishes.
* `TauCeti.Bialgebra.characterDifferential_toPoints`,
  `TauCeti.Bialgebra.span_characterDifferential_toPoints`: for a finite constant group, a point
  `g` maps to the class of `[g] - 1`, and a generator of a cyclic group spans `ω_{H^D}`.

## References

* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), 1–39, §9.2, Définition 17.
* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Cambridge J. Math. 1 (2013),
  145–237, §5.1.
-/

public section

open Coalgebra

namespace TauCeti.Bialgebra

section GroupLike

variable (R B : Type*) [CommRing R] [CommRing B] [_root_.Bialgebra R B]

/-- The cotangent class of a group-like element `g` is the class of `g - 1`. -/
theorem cotangentMap_val_groupLike (g : GroupLike R B) :
    cotangentMap R B g.val =
      (AugmentationIdeal R B).toCotangent
        ⟨g.val - 1, by simp [RingHom.mem_ker, g.isGroupLikeElem_val.counit_eq_one]⟩ := by
  rw [cotangentMap_apply]
  congr 2
  rw [g.isGroupLikeElem_val.counit_eq_one, map_one]

/-- The class `g ↦ [g - 1]` of a group-like element in the augmentation cotangent space. It is
additive, because `gh - 1 = (g - 1)(h - 1) + (g - 1) + (h - 1)` and `(g - 1)(h - 1)` lies in the
square of the augmentation ideal. -/
noncomputable def groupLikeCotangentHom : Additive (GroupLike R B) →+ CotangentSpace R B where
  toFun g := cotangentMap R B g.toMul.val
  map_zero' := by simp
  map_add' g h := by
    simp only [toMul_add, GroupLike.val_mul, cotangentMap_mul,
      g.toMul.isGroupLikeElem_val.counit_eq_one, h.toMul.isGroupLikeElem_val.counit_eq_one,
      one_smul, add_comm]

/-- `groupLikeCotangentHom` sends a group-like element to its cotangent class. -/
@[simp]
theorem groupLikeCotangentHom_apply (g : Additive (GroupLike R B)) :
    groupLikeCotangentHom R B g = cotangentMap R B g.toMul.val :=
  (rfl)

end GroupLike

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
    exact ⟨ConvolutionDual.algHomMulEquivGroupLike R A x.toMul, rfl⟩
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
is the constant group `G`, which is étale, so `ω_{H^D} = 0`. The proof only uses that `G` is a
finite monoid. -/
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

/-- The group-like elements `[g]` of a group algebra, as a monoid homomorphism. -/
private noncomputable def ofGroupLike (G : Type*) [CommGroup G] :
    G →* GroupLike R (MonoidAlgebra R G) where
  toFun g := ⟨MonoidAlgebra.of R G g, MonoidAlgebra.isGroupLikeElem_of g⟩
  map_one' := GroupLike.val_injective (map_one (MonoidAlgebra.of R G))
  map_mul' g h := GroupLike.val_injective (map_mul (MonoidAlgebra.of R G) g h)

/-- **The cotangent space of a group algebra is generated by the classes `[g] - 1`.** If `g`
generates the group, the single class of `[g] - 1` already generates it: for `μ_n`, the class of
`t - 1` generates `ω_{μ_n}`. -/
theorem span_cotangentMap_of_eq_top {G : Type*} [CommGroup G] (g : G)
    (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    Submodule.span R {cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.of R G g)} = ⊤ := by
  let F : Additive G →+ CotangentSpace R (MonoidAlgebra R G) :=
    (groupLikeCotangentHom R (MonoidAlgebra R G)).comp (ofGroupLike R G).toAdditive
  have hF (h : G) : F (Additive.ofMul h) =
      cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.of R G h) := (rfl)
  rw [eq_top_iff]
  rintro c -
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R (MonoidAlgebra R G) c
  induction a using MonoidAlgebra.induction_on with
  | of h =>
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg h)
    rw [← hF (g ^ k), ofMul_zpow, map_zsmul, hF]
    exact Submodule.smul_of_tower_mem _ k (Submodule.mem_span_singleton_self _)
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | smul r a ha => simpa only [map_smul] using Submodule.smul_mem _ r ha

/-- **A generator of a finite cyclic constant group spans `ω_{H^D}`.** For the constant group
`ℤ/n`, the character differential of `1` generates the conormal module `ω_{μ_n}` of its Cartier
dual. -/
theorem span_characterDifferential_toPoints [CommGroup G] (g : G)
    (hg : ∀ h, h ∈ Subgroup.zpowers g) :
    Submodule.span R {(characterDifferential R (ConstantGroup.coordinateRing R G)
      (Additive.ofMul (ConstantGroup.toPoints R G g)))} = ⊤ := by
  let e : CotangentSpace R (MonoidAlgebra R G) ≃ₗ[R]
      CotangentSpace R (ConvolutionDual R (ConstantGroup.coordinateRing R G)) :=
    (ConvolutionDual.evalBialgEquiv R (MonoidAlgebra R G)).cotangentSpaceEquiv
  have h := congrArg (Submodule.map e.toLinearMap)
    (span_cotangentMap_of_eq_top R g hg)
  rwa [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap, Submodule.map_top,
    LinearEquiv.range, ← characterDifferential_toPoints] at h

end Examples

end TauCeti.Bialgebra
