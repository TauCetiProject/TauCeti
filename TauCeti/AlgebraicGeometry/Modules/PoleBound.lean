/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.HasZeroIdeal.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Vanishing
import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.CategoryTheory.Adjunction.EpiMono
import TauCeti.CategoryTheory.Functor.ReflectsIso.Faithful
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Morphisms with bounded poles

Let `j : U ⟶ X` be a morphism of schemes, for instance the inclusion of the complement of a closed
subscheme `D = V(I)`, and let `M` and `N` be `𝒪_X`-modules. A morphism `φ : j^* M ⟶ j^* N` is a
morphism from `M` to `N` with poles along `D`. This file defines what it means for these poles to be
bounded by the ideal sheaf `I`: the product of `φ` with functions in `I` extends to a morphism
`M ⊗ I ⟶ N` on `X`. If `I` is the ideal sheaf of `n` times an effective Cartier divisor `D₀` and `N`
is locally free, this says that `φ` comes from a morphism `M ⟶ N(n D₀)`.

Bounds are weaker for smaller ideals. The bounds `I` and `J` of two morphisms give the bound `I * J`
of their composite if `I ⊗ J ≅ I * J`, for instance if `J` is the ideal sheaf of an effective
Cartier divisor, and for all `I` and `J` if the source and the target of the first morphism are
finite locally free. Bounds by `I` are preserved by base change if the pullback of `I` is the
inverse image ideal, for instance if `I` and its inverse image are ideal sheaves of effective
Cartier divisors.

More generally, a pair of ideal sheaves `I` and `J` bounds a morphism by a difference of divisors:
if `I` and `J` are the ideal sheaves of effective Cartier divisors `D` and `D'`, the morphism is
required to come from a morphism `M ⟶ N(D - D')`. So for disjoint `D` and `D'` it may have poles
along `D` and must have zeros along `D'`. The case `J = ⊤` is the bound by `I`.

Let `X` be quasi-compact, `I` locally finitely generated and `U` a quasi-compactly embedded open
containing the complement of `V(I)`. If `M` is of finite type and `N` is quasi-coherent with
sections determined by their restrictions to `U`, then every morphism has poles bounded by a power
of `I`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedBy`: the poles of a morphism
  `j^* M ⟶ j^* N` are bounded by an ideal sheaf;
* `AlgebraicGeometry.Scheme.Modules.Hom.hasPolesBoundedBy_top_iff`: a morphism has poles bounded by
  the unit ideal if and only if it extends to `X`;
* `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedBy.comp`,
  `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedBy.comp_of_mono`: bounds multiply under
  composition;
* `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedBy.tensorLeft`: tensoring with a module on
  `X` keeps a bound;
* `AlgebraicGeometry.Scheme.Modules.Hom.hasPolesBoundedBy_inv_map`: a bound for the inverse of a
  morphism on `X` which is an isomorphism on `U`;
* `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedBy.pullback`: base change of bounds;
* `AlgebraicGeometry.Scheme.Modules.Hom.exists_epi_comp_eq_pullback_map`: base change of the
  extension `M ⊗ I ⟶ N` which exhibits a bound, for arbitrary ideal sheaves `I`;
* `AlgebraicGeometry.Scheme.Modules.Hom.hasPolesBoundedBy_iff_of_flat`: bounds can be tested on a
  flat covering of `X`, if `N` is quasi-coherent, `N ⟶ j_* j^* N` is a monomorphism and `j` is
  quasi-compact and quasi-separated;
* `AlgebraicGeometry.Scheme.Modules.Hom.hasPolesBoundedBy_iff_pullback_map_eq_zero`: if the poles
  are bounded by `I * J`, they are bounded by `I` exactly when a morphism vanishes on `V(J)`. This
  requires that `j` is flat, that `V(J)` is an effective Cartier divisor, and that `N ⊗ J ⟶ N` and
  `N ⟶ j_* j^* N` are monomorphisms;
* `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedByDiv`: bounds by a difference of divisors;
* `AlgebraicGeometry.Scheme.Modules.Hom.hasPolesBoundedByDiv_iff_pullback_map_eq_zero`: if the poles
  are bounded by `I`, they are bounded by `I` divided by `J` exactly when a morphism vanishes on
  `V(J)`;
* `AlgebraicGeometry.Scheme.Modules.Hom.hasPolesBoundedByDiv_mul_right_iff`,
  `AlgebraicGeometry.Scheme.Modules.Hom.hasPolesBoundedByDiv_iff_of_mul_eq`: common divisors cancel,
  so that the bound only depends on the difference;
* `AlgebraicGeometry.Scheme.Modules.Hom.eventually_hasPolesBoundedBy_pow`: if `X`, `I`, `U`, `M` and
  `N` satisfy the conditions of the last paragraph before this list, the poles are
  bounded by `I ^ n` for all large `n`.

## References

* The Stacks Project, *Cohomology of Schemes*, Tag 01YB: morphisms on the complement of `V(I)`
  extend after multiplication by a power of `I`.
-/

public section

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules.Hom

universe u

variable {X U : Scheme.{u}} {j : U ⟶ X} {I J : X.IdealSheafData} {M N P : X.Modules}
  {φ : (pullback j).obj M ⟶ (pullback j).obj N}

/-- For `j : U ⟶ X`, the morphism `φ : j^* M ⟶ j^* N` **has poles bounded by the ideal sheaf `I`**
if its product with functions in `I` extends to `X`: there is a morphism `M ⊗ I ⟶ N` whose pullback
to `U` is the multiplication `M ⊗ I ⟶ M` followed by `φ`. -/
def HasPolesBoundedBy (φ : (pullback j).obj M ⟶ (pullback j).obj N) (I : X.IdealSheafData) :
    Prop :=
  ∃ g : M ⊗ I.sheaf ⟶ N, (pullback j).map g = (pullback j).map (I.tensorSheafι M) ≫ φ

/-- The defining property of `HasPolesBoundedBy`. -/
theorem hasPolesBoundedBy_iff : φ.HasPolesBoundedBy I ↔
    ∃ g : M ⊗ I.sheaf ⟶ N, (pullback j).map g = (pullback j).map (I.tensorSheafι M) ≫ φ := Iff.rfl

/-- A morphism `j^* M ⟶ j^* N` has poles bounded by the unit ideal, that is, no poles, if and only
if it is the pullback of a morphism `M ⟶ N`. -/
@[simp]
theorem hasPolesBoundedBy_top_iff :
    φ.HasPolesBoundedBy ⊤ ↔ ∃ g : M ⟶ N, (pullback j).map g = φ := by
  have : IsIso ((⊤ : X.IdealSheafData).tensorSheafι M) :=
    (hasZeroIdeal_top_iff _).mp (IdealSheafData.hasZeroIdeal_tensorSheafι _ _)
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨inv ((⊤ : X.IdealSheafData).tensorSheafι M) ≫ g, by simp [hg]⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact ⟨(⊤ : X.IdealSheafData).tensorSheafι M ≫ g, by simp⟩

namespace HasPolesBoundedBy

/-- A bound on the poles is weaker for a smaller ideal. -/
theorem mono (h : φ.HasPolesBoundedBy I) (hJ : J ≤ I) : φ.HasPolesBoundedBy J := by
  obtain ⟨g, hg⟩ := h
  refine ⟨M ◁ J.sheafHomOfLE hJ ≫ g, ?_⟩
  rw [Functor.map_comp, hg, ← Functor.map_comp_assoc]
  congr 2
  simp [IdealSheafData.tensorSheafι_eq_whiskerLeft_sheafιUnit, ← whiskerLeft_comp_assoc]

/-- Bounds on poles multiply under composition, if the ideals `I` and `J` satisfy
`I ⊗ J ≅ I * J`. This holds when `J` is the ideal of an effective Cartier divisor. -/
theorem comp {ψ : (pullback j).obj N ⟶ (pullback j).obj P} (hφ : φ.HasPolesBoundedBy I)
    (hψ : ψ.HasPolesBoundedBy J) [IsIso (IdealSheafData.sheafMul I J)] :
    (φ ≫ ψ).HasPolesBoundedBy (I * J) := by
  obtain ⟨g, hg⟩ := hφ
  obtain ⟨g', hg'⟩ := hψ
  -- Identify `(M ⊗ I) ⊗ J` with `M ⊗ (I * J)` over `M`.
  obtain ⟨e, he⟩ := hasZeroIdeal_iff.mp
    ((J.hasZeroIdeal_tensorSheafι (M ⊗ I.sheaf)).comp_of_isIso_sheafMul
      (I.hasZeroIdeal_tensorSheafι M))
  refine ⟨e.inv ≫ g ▷ J.sheaf ≫ g', ?_⟩
  rw [← cancel_epi ((pullback j).map e.hom), ← Functor.map_comp, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, he, Functor.map_comp, hg', ← Functor.map_comp_assoc,
    IdealSheafData.tensorSheafι_naturality]
  simp [hg]

/-- Bounds on poles multiply under composition, if `M ⊗ I ⟶ M` and `N ⊗ J ⟶ N` are monomorphisms.
This holds for all ideals `I` and `J` if `M` and `N` are finite locally free. -/
theorem comp_of_mono {ψ : (pullback j).obj N ⟶ (pullback j).obj P} (hφ : φ.HasPolesBoundedBy I)
    (hψ : ψ.HasPolesBoundedBy J) [Mono (I.tensorSheafι M)] [Mono (J.tensorSheafι N)] :
    (φ ≫ ψ).HasPolesBoundedBy (I * J) := by
  obtain ⟨g, hg⟩ := hφ
  obtain ⟨g', hg'⟩ := hψ
  have := IdealSheafData.epi_sheafMul I J
  -- The epimorphism `M ⊗ I ⊗ J ⟶ M ⊗ (I * J)`, and its composite with multiplication.
  let π := M ◁ IdealSheafData.sheafMul I J
  have hπ : π ≫ (I * J).tensorSheafι M =
      (α_ M I.sheaf J.sheaf).inv ≫ J.tensorSheafι (M ⊗ I.sheaf) ≫ I.tensorSheafι M := by
    simp only [π, IdealSheafData.tensorSheafι_eq_whiskerLeft_sheafιUnit, ← whiskerLeft_comp_assoc,
      IdealSheafData.sheafMul_sheafιUnit, tensorHom_def', unitors_equal, Category.assoc,
      rightUnitor_naturality]
    simp
  have hg₁ := IdealSheafData.tensorSheafι_naturality J g
  -- The kernel of `π` vanishes in `M ⊗ I`, hence in `N ⊗ J`.
  have h₀ : kernel.ι π ≫ (α_ M I.sheaf J.sheaf).inv ≫ J.tensorSheafι (M ⊗ I.sheaf) = 0 := by
    rw [← cancel_mono (I.tensorSheafι M), Category.assoc, Category.assoc, ← hπ]
    simp
  have h : kernel.ι π ≫ (α_ M I.sheaf J.sheaf).inv ≫ g ▷ J.sheaf = 0 := by
    rw [← cancel_mono (J.tensorSheafι N), Category.assoc, Category.assoc, hg₁, reassoc_of% h₀]
    simp
  refine ⟨Abelian.epiDesc π ((α_ M I.sheaf J.sheaf).inv ≫ g ▷ J.sheaf ≫ g')
    (by rw [reassoc_of% h, zero_comp]), ?_⟩
  rw [← cancel_epi ((pullback j).map π), ← Functor.map_comp, Abelian.comp_epiDesc,
    ← Functor.map_comp_assoc, hπ]
  simp only [Functor.map_comp, Category.assoc, hg']
  rw [← Functor.map_comp_assoc _ (g ▷ _), hg₁, Functor.map_comp]
  simp [hg]

/-- Composition with the pullback of a morphism `M' ⟶ M` on `X` keeps a bound on the poles. -/
theorem map_comp {M' : X.Modules} (h : φ.HasPolesBoundedBy I) (a : M' ⟶ M) :
    ((pullback j).map a ≫ φ).HasPolesBoundedBy I := by
  obtain ⟨g, hg⟩ := h
  refine ⟨a ▷ I.sheaf ≫ g, ?_⟩
  rw [Functor.map_comp, hg, ← Functor.map_comp_assoc, IdealSheafData.tensorSheafι_naturality,
    Functor.map_comp_assoc]

/-- Composition with the pullback of a morphism `N ⟶ N'` on `X` keeps a bound on the poles. -/
theorem comp_map {N' : X.Modules} (h : φ.HasPolesBoundedBy I) (b : N ⟶ N') :
    (φ ≫ (pullback j).map b).HasPolesBoundedBy I := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g ≫ b, by rw [Functor.map_comp, hg, Category.assoc]⟩

/-- Tensoring with a module `K` on `X` keeps a bound on the poles. The tensor product of `φ` with
`K` is the morphism `j^* (K ⊗ M) ≅ j^* K ⊗ j^* M ⟶ j^* K ⊗ j^* N ≅ j^* (K ⊗ N)`. -/
theorem tensorLeft (h : φ.HasPolesBoundedBy I) (K : X.Modules) :
    (δ (pullback j) K M ≫ (pullback j).obj K ◁ φ ≫ μ (pullback j) K N).HasPolesBoundedBy I := by
  obtain ⟨g, hg⟩ := h
  refine ⟨(α_ K M I.sheaf).hom ≫ K ◁ g, ?_⟩
  rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft (pullback j) K g, hg,
    MonoidalCategory.whiskerLeft_comp_assoc, IdealSheafData.tensorSheafι_tensor, Functor.map_comp,
    Functor.Monoidal.map_whiskerLeft]
  simp

/-- **Base change of bounds on poles.** In a commutative square with bottom side `g : X' ⟶ X`, if
`φ : j^* M ⟶ j^* N` has poles bounded by `I`, then the pullback of `φ`, a morphism
`j'^* g^* M ⟶ j'^* g^* N`, has poles bounded by the inverse image ideal of `I`. This requires
`g^* I` to be the inverse image ideal, which holds when `I` and the inverse image are ideals of
effective Cartier divisors. -/
protected theorem pullback (h : φ.HasPolesBoundedBy I) {X' U' : Scheme.{u}} {j' : U' ⟶ X'}
    {g : X' ⟶ X} {g' : U' ⟶ U} (sq : CommSq g' j' j g) [IsIso (I.pullbackSheafHom g)] :
    ((pullbackCompIsoOfCommSq sq).inv.app M ≫
      (pullback g').map φ ≫ (pullbackCompIsoOfCommSq sq).hom.app N).HasPolesBoundedBy
        (I.comap g) := by
  obtain ⟨a, ha⟩ := h
  -- Identify `g^* (M ⊗ I)` with `g^* M ⊗ I.comap g` over `g^* M`.
  obtain ⟨e, he⟩ := hasZeroIdeal_iff.mp ((I.hasZeroIdeal_tensorSheafι M).pullback_map g)
  refine ⟨e.inv ≫ (pullback g).map a, ?_⟩
  rw [← cancel_epi ((pullback j').map e.hom), ← Functor.map_comp, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, he]
  exact pullback_map_pullback_map_eq sq ha

end HasPolesBoundedBy

/-- The pullback of a morphism on `X` has poles bounded by every ideal. -/
@[simp]
theorem hasPolesBoundedBy_map (I : X.IdealSheafData) (g : M ⟶ N) :
    ((pullback j).map g).HasPolesBoundedBy I :=
  (hasPolesBoundedBy_top_iff.mpr ⟨g, rfl⟩).mono le_top

/-- Let `g : M ⟶ N` be a morphism on `X` whose pullback along `j` is an isomorphism. If the
multiplication `N ⊗ I ⟶ N` factors through `g`, then the inverse of `j^* g` has poles bounded by
`I`. If `g` is a monomorphism, the condition says that `I N` is contained in the image of `g`. -/
theorem hasPolesBoundedBy_inv_map {g : M ⟶ N} [IsIso ((pullback j).map g)]
    (h : N ⊗ I.sheaf ⟶ M) (w : h ≫ g = I.tensorSheafι N) :
    (inv ((pullback j).map g)).HasPolesBoundedBy I :=
  ⟨h, by rw [IsIso.eq_comp_inv, ← Functor.map_comp, w]⟩

/-- Composition with the pullback of an isomorphism `M' ⟶ M` on `X` does not change the bounds on
the poles. -/
@[simp]
theorem hasPolesBoundedBy_map_comp_iff {M' : X.Modules} (a : M' ⟶ M) [IsIso a] :
    ((pullback j).map a ≫ φ).HasPolesBoundedBy I ↔ φ.HasPolesBoundedBy I :=
  ⟨fun h ↦ by simpa using h.map_comp (inv a), fun h ↦ h.map_comp a⟩

/-- Composition with the pullback of an isomorphism `N ⟶ N'` on `X` does not change the bounds on
the poles. -/
@[simp]
theorem hasPolesBoundedBy_comp_map_iff {N' : X.Modules} (b : N ⟶ N') [IsIso b] :
    (φ ≫ (pullback j).map b).HasPolesBoundedBy I ↔ φ.HasPolesBoundedBy I :=
  ⟨fun h ↦ by simpa using h.comp_map (inv b), fun h ↦ h.comp_map b⟩

/-- **Base change of extensions.** Let `a : M ⊗ I ⟶ N` be an extension of the product of
`φ : j^* M ⟶ j^* N` with functions in `I`. In a commutative square with bottom side `g : X' ⟶ X`
such that `g^* N ⟶ j'_* j'^* g^* N` is a monomorphism, the pullback of `a` is the composite of an
epimorphism `q : g^* (M ⊗ I) ⟶ g^* M ⊗ I.comap g`, which is not specified further, and an extension
`a' : g^* M ⊗ I.comap g ⟶ g^* N` of the product of the pullback of `φ` with functions in the inverse
image ideal of `I`. Here `g^* I` need not be isomorphic to `I.comap g`. -/
theorem exists_epi_comp_eq_pullback_map {a : M ⊗ I.sheaf ⟶ N}
    (ha : (pullback j).map a = (pullback j).map (I.tensorSheafι M) ≫ φ) {X' U' : Scheme.{u}}
    {j' : U' ⟶ X'} {g : X' ⟶ X} {g' : U' ⟶ U} (sq : CommSq g' j' j g)
    [Mono ((pullbackPushforwardAdjunction j').unit.app ((pullback g).obj N))] :
    ∃ (q : (pullback g).obj (M ⊗ I.sheaf) ⟶ (pullback g).obj M ⊗ (I.comap g).sheaf)
      (a' : (pullback g).obj M ⊗ (I.comap g).sheaf ⟶ (pullback g).obj N), Epi q ∧
        q ≫ a' = (pullback g).map a ∧ (pullback j').map a' =
          (pullback j').map ((I.comap g).tensorSheafι ((pullback g).obj M)) ≫
            (pullbackCompIsoOfCommSq sq).inv.app M ≫
              (pullback g').map φ ≫ (pullbackCompIsoOfCommSq sq).hom.app N := by
  have h := pullback_map_pullback_map_eq sq ha
  set ψ := (pullbackCompIsoOfCommSq sq).inv.app M ≫
    (pullback g').map φ ≫ (pullbackCompIsoOfCommSq sq).hom.app N
  let q : (pullback g).obj (M ⊗ I.sheaf) ⟶ (pullback g).obj M ⊗ (I.comap g).sheaf :=
    (Functor.Monoidal.μIso (pullback g) M I.sheaf).inv ≫ (pullback g).obj M ◁ I.pullbackSheafHom g
  have hq : q ≫ (I.comap g).tensorSheafι _ = (pullback g).map (I.tensorSheafι M) := by
    rw [Category.assoc, ← IdealSheafData.μ_pullback_map_tensorSheafι, Functor.Monoidal.μIso_inv,
      Functor.Monoidal.δ_μ_assoc]
  have : Epi ((pullback g).obj M ◁ I.pullbackSheafHom g) :=
    (tensorLeft ((pullback g).obj M)).map_epi (I.pullbackSheafHom g)
  have : Epi q := epi_comp _ _
  -- The pullback of `a` vanishes on the kernel of `q`, because it does so on `U'`.
  have hker : kernel.ι q ≫ (pullback g).map a = 0 := by
    refine (pullbackPushforwardAdjunction j').map_injective_of_mono_unit_app ?_
    rw [Functor.map_comp, h, ← hq, ← Functor.map_comp_assoc, kernel.condition_assoc, zero_comp,
      Functor.map_zero, zero_comp, Functor.map_zero]
  have ha' : q ≫ Abelian.epiDesc q _ hker = (pullback g).map a := Abelian.comp_epiDesc q _ hker
  refine ⟨q, Abelian.epiDesc q _ hker, inferInstance, ha', ?_⟩
  rw [← cancel_epi ((pullback j').map q), ← Functor.map_comp, ha', h, ← hq, Functor.map_comp,
    Category.assoc]

/-- The poles of `φ : j^* M ⟶ j^* N` are bounded by `I` if and only if the product of the adjunct
`M ⟶ j_* j^* N` of `φ` with functions in `I` factors through the unit `N ⟶ j_* j^* N`. -/
theorem hasPolesBoundedBy_iff_exists_comp_unit_eq : φ.HasPolesBoundedBy I ↔
    ∃ g : M ⊗ I.sheaf ⟶ N, g ≫ (pullbackPushforwardAdjunction j).unit.app N =
      I.tensorSheafι M ≫ (pullbackPushforwardAdjunction j).homEquiv _ _ φ := by
  rw [hasPolesBoundedBy_iff]
  refine exists_congr fun g ↦ ?_
  rw [← ((pullbackPushforwardAdjunction j).homEquiv _ _).injective.eq_iff,
    Adjunction.homEquiv_naturality_left, ← Category.comp_id ((pullback j).map g),
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_id]

/-- **Bounds on poles are local for flat coverings.** Let `N` be quasi-coherent such that
`N ⟶ j_* j^* N` is a monomorphism, let `j` be quasi-compact and quasi-separated, and let
`g i : X' i ⟶ X` be a jointly surjective family of flat morphisms, for instance an open covering.
Then the poles of `φ : j^* M ⟶ j^* N` are bounded by `I` if and only if, for every `i`, the poles of
the base change of `φ` along `g i` are bounded by the inverse image of `I`. -/
theorem hasPolesBoundedBy_iff_of_flat [QuasiCompact j] [QuasiSeparated j] [N.IsQuasicoherent]
    [Mono ((pullbackPushforwardAdjunction j).unit.app N)] {ι : Type*} {X' U' : ι → Scheme.{u}}
    {j' : ∀ i, U' i ⟶ X' i} {g : ∀ i, X' i ⟶ X} {g' : ∀ i, U' i ⟶ U} [∀ i, Flat (g i)]
    (hg : ∀ x, ∃ i, x ∈ Set.range (g i)) (H : ∀ i, IsPullback (g' i) (j' i) j (g i)) :
    φ.HasPolesBoundedBy I ↔ ∀ i, HasPolesBoundedBy
      ((pullbackCompIsoOfCommSq (H i).toCommSq).inv.app M ≫ (pullback (g' i)).map φ ≫
        (pullbackCompIsoOfCommSq (H i).toCommSq).hom.app N) (I.comap (g i)) := by
  refine ⟨fun h i ↦ h.pullback (H i).toCommSq, fun h ↦ ?_⟩
  have := IsRegularMonoCategory.regularMonoOfMono ((pullbackPushforwardAdjunction j).unit.app N)
  rw [hasPolesBoundedBy_iff_exists_comp_unit_eq,
    (jointlyFaithful_pullback_of_flat g hg).exists_comp_eq_iff]
  intro i
  obtain ⟨a, ha⟩ := hasPolesBoundedBy_iff_exists_comp_unit_eq.mp (h i)
  -- The base change morphism of `j_* j^* N` is an isomorphism, by flat base change.
  have := isIso_pushforwardBaseChange_app (H i) ((pullback j).obj N)
  obtain ⟨e, he⟩ := hasZeroIdeal_iff.mp ((I.hasZeroIdeal_tensorSheafι M).pullback_map (g i))
  have key {A : X.Modules} (b : (pullback j).obj A ⟶ (pullback j).obj N) :
      (pullback (g i)).map ((pullbackPushforwardAdjunction j).homEquiv _ _ b) ≫
          (pushforwardBaseChange (H i).toCommSq).app ((pullback j).obj N) =
        (pullbackPushforwardAdjunction (j' i)).homEquiv _ _
          ((pullbackCompIsoOfCommSq (H i).toCommSq).inv.app A ≫ (pullback (g' i)).map b) := by
    rw [pullbackCompIsoOfCommSq_inv_app_eq_flip,
      (H i).toCommSq.flip.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map]
  -- The base change of the unit of `j` is the unit of `j' i`.
  have hu : (pullback (g i)).map ((pullbackPushforwardAdjunction j).unit.app N) ≫
        (pushforwardBaseChange (H i).toCommSq).app ((pullback j).obj N) =
      (pullbackPushforwardAdjunction (j' i)).homEquiv _ _
        ((pullbackCompIsoOfCommSq (H i).toCommSq).inv.app N) := by
    simpa only [Adjunction.homEquiv_id, CategoryTheory.Functor.map_id, Functor.comp_obj,
      Category.comp_id] using key (𝟙 _)
  have ha' : a ≫ (pullbackPushforwardAdjunction (j' i)).homEquiv _ _
        ((pullbackCompIsoOfCommSq (H i).toCommSq).inv.app N) =
      (I.comap (g i)).tensorSheafι _ ≫ (pullbackPushforwardAdjunction (j' i)).homEquiv _ _
        ((pullbackCompIsoOfCommSq (H i).toCommSq).inv.app M ≫ (pullback (g' i)).map φ) := by
    rw [Adjunction.homEquiv_unit, reassoc_of% ha, ← Adjunction.homEquiv_naturality_right]
    simp only [Category.assoc, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id]
  refine ⟨e.hom ≫ a, (cancel_mono
    ((pushforwardBaseChange (H i).toCommSq).app ((pullback j).obj N))).mp ?_⟩
  simp only [Functor.map_comp, Category.assoc, hu, ha', key, reassoc_of% he]

/-! ### Bounds by a difference of divisors -/

/-- For `j : U ⟶ X`, the morphism `φ : j^* M ⟶ j^* N` **has poles bounded by `I` divided by `J`**,
for ideal sheaves `I` and `J`, if its product with functions in `I` extends to a morphism on `X`
with values in `N ⊗ J`: there is a morphism `M ⊗ I ⟶ N ⊗ J` whose composite with the multiplication
`N ⊗ J ⟶ N` restricts on `U` to the multiplication `M ⊗ I ⟶ M` followed by `φ`. If `I` and `J` are
the ideal sheaves of effective Cartier divisors `D` and `D'` and `N` is locally free, this says that
`φ` comes from a morphism `M ⟶ N(D - D')`. -/
def HasPolesBoundedByDiv (φ : (pullback j).obj M ⟶ (pullback j).obj N) (I J : X.IdealSheafData) :
    Prop :=
  ∃ g : M ⊗ I.sheaf ⟶ N ⊗ J.sheaf,
    (pullback j).map (g ≫ J.tensorSheafι N) = (pullback j).map (I.tensorSheafι M) ≫ φ

/-- The defining property of `HasPolesBoundedByDiv`. -/
theorem hasPolesBoundedByDiv_iff : φ.HasPolesBoundedByDiv I J ↔
    ∃ g : M ⊗ I.sheaf ⟶ N ⊗ J.sheaf,
      (pullback j).map (g ≫ J.tensorSheafι N) = (pullback j).map (I.tensorSheafι M) ≫ φ := Iff.rfl

/-- Poles bounded by `I` divided by the unit ideal are poles bounded by `I`. -/
@[simp]
theorem hasPolesBoundedByDiv_top_right_iff :
    φ.HasPolesBoundedByDiv I ⊤ ↔ φ.HasPolesBoundedBy I := by
  have : IsIso ((⊤ : X.IdealSheafData).tensorSheafι N) :=
    (hasZeroIdeal_top_iff _).mp (IdealSheafData.hasZeroIdeal_tensorSheafι _ _)
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨_, hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨g ≫ inv ((⊤ : X.IdealSheafData).tensorSheafι N), by simpa using hg⟩⟩

/-- The pullback of a morphism on `X` has poles bounded by `I` divided by `J` if `I ≤ J`. -/
theorem hasPolesBoundedByDiv_map (hIJ : I ≤ J) (g : M ⟶ N) :
    ((pullback j).map g).HasPolesBoundedByDiv I J := by
  refine ⟨M ◁ I.sheafHomOfLE hIJ ≫ g ▷ J.sheaf, ?_⟩
  rw [Category.assoc, IdealSheafData.tensorSheafι_naturality, ← Functor.map_comp]
  congr 1
  simp [IdealSheafData.tensorSheafι_eq_whiskerLeft_sheafιUnit, ← whiskerLeft_comp_assoc]

namespace HasPolesBoundedByDiv

/-- A bound by `I` divided by `J` gives a bound by `I`. -/
theorem hasPolesBoundedBy (h : φ.HasPolesBoundedByDiv I J) : φ.HasPolesBoundedBy I :=
  h.imp' (· ≫ J.tensorSheafι N) fun _ ↦ id

/-- A bound by `I` divided by `J` is weaker for smaller `I` and for larger `J`. -/
theorem mono (h : φ.HasPolesBoundedByDiv I J) {I' J' : X.IdealSheafData} (hI : I' ≤ I)
    (hJ : J ≤ J') : φ.HasPolesBoundedByDiv I' J' := by
  obtain ⟨g, hg⟩ := h
  refine ⟨M ◁ I'.sheafHomOfLE hI ≫ g ≫ N ◁ J.sheafHomOfLE hJ, ?_⟩
  have h₁ : N ◁ J.sheafHomOfLE hJ ≫ J'.tensorSheafι N = J.tensorSheafι N := by
    simp [IdealSheafData.tensorSheafι_eq_whiskerLeft_sheafιUnit, ← whiskerLeft_comp_assoc]
  have h₂ : M ◁ I'.sheafHomOfLE hI ≫ I.tensorSheafι M = I'.tensorSheafι M := by
    simp [IdealSheafData.tensorSheafι_eq_whiskerLeft_sheafιUnit, ← whiskerLeft_comp_assoc]
  rw [Category.assoc, Category.assoc, h₁, Functor.map_comp, hg, ← Functor.map_comp_assoc, h₂]

/-- Composition with the pullback of a morphism `M' ⟶ M` on `X` keeps a bound. -/
theorem map_comp {M' : X.Modules} (h : φ.HasPolesBoundedByDiv I J) (a : M' ⟶ M) :
    ((pullback j).map a ≫ φ).HasPolesBoundedByDiv I J := by
  obtain ⟨g, hg⟩ := h
  refine ⟨a ▷ I.sheaf ≫ g, ?_⟩
  rw [Category.assoc, Functor.map_comp, hg, ← Functor.map_comp_assoc,
    IdealSheafData.tensorSheafι_naturality, Functor.map_comp_assoc]

/-- Composition with the pullback of a morphism `N ⟶ N'` on `X` keeps a bound. -/
theorem comp_map {N' : X.Modules} (h : φ.HasPolesBoundedByDiv I J) (b : N ⟶ N') :
    (φ ≫ (pullback j).map b).HasPolesBoundedByDiv I J := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g ≫ b ▷ J.sheaf, ?_⟩
  rw [Category.assoc, IdealSheafData.tensorSheafι_naturality, ← Category.assoc, Functor.map_comp,
    hg, Category.assoc]

/-- **Base change of bounds.** In a commutative square with bottom side `g : X' ⟶ X`, if
`φ : j^* M ⟶ j^* N` has poles bounded by `I` divided by `J`, then the pullback of `φ` has poles
bounded by the inverse image of `I` divided by that of `J`. This requires `g^* I` to be the inverse
image ideal, which holds when `I` and the inverse image are ideals of effective Cartier divisors. -/
protected theorem pullback (h : φ.HasPolesBoundedByDiv I J) {X' U' : Scheme.{u}} {j' : U' ⟶ X'}
    {g : X' ⟶ X} {g' : U' ⟶ U} (sq : CommSq g' j' j g) [IsIso (I.pullbackSheafHom g)] :
    ((pullbackCompIsoOfCommSq sq).inv.app M ≫
      (pullback g').map φ ≫ (pullbackCompIsoOfCommSq sq).hom.app N).HasPolesBoundedByDiv
        (I.comap g) (J.comap g) := by
  obtain ⟨a, ha⟩ := h
  -- Identify `g^* (M ⊗ I)` with `g^* M ⊗ I.comap g` over `g^* M`.
  obtain ⟨e, he⟩ := hasZeroIdeal_iff.mp ((I.hasZeroIdeal_tensorSheafι M).pullback_map g)
  refine ⟨e.inv ≫ (pullback g).map a ≫ δ (pullback g) N J.sheaf ≫
    (pullback g).obj N ◁ J.pullbackSheafHom g, ?_⟩
  rw [← cancel_epi ((pullback j').map e.hom), ← Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, he, Category.assoc, Category.assoc,
    ← IdealSheafData.μ_pullback_map_tensorSheafι, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp]
  exact pullback_map_pullback_map_eq sq ha

/-- Restriction along `k : V ⟶ U` keeps a bound. -/
theorem restrict (h : φ.HasPolesBoundedByDiv I J) {V : Scheme.{u}} {k : V ⟶ U} {j' : V ⟶ X}
    (hk : k ≫ j = j') :
    (eqToHom (congrArg (fun i ↦ (Scheme.Modules.pullback i).obj M) hk.symm) ≫
      (pullbackComp k j).inv.app M ≫ (Scheme.Modules.pullback k).map φ ≫
        (pullbackComp k j).hom.app N ≫
        eqToHom (congrArg (fun i ↦ (Scheme.Modules.pullback i).obj N) hk)).HasPolesBoundedByDiv
          I J := by
  subst hk
  refine h.imp fun g hg ↦ ?_
  have h₁ := (pullbackComp k j).inv.naturality (g ≫ J.tensorSheafι N)
  have h₂ := (pullbackComp k j).inv.naturality (I.tensorSheafι M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, reassoc_of% h₂,
    ← Functor.map_comp_assoc, ← hg, ← reassoc_of% h₁]
  simp

end HasPolesBoundedByDiv

/-- Restriction along `k : V ⟶ U` keeps a bound on the poles. -/
theorem HasPolesBoundedBy.restrict (h : φ.HasPolesBoundedBy I) {V : Scheme.{u}} {k : V ⟶ U}
    {j' : V ⟶ X} (hk : k ≫ j = j') :
    (eqToHom (congrArg (fun i ↦ (pullback i).obj M) hk.symm) ≫
      (pullbackComp k j).inv.app M ≫ (pullback k).map φ ≫ (pullbackComp k j).hom.app N ≫
        eqToHom (congrArg (fun i ↦ (pullback i).obj N) hk)).HasPolesBoundedBy I := by
  rw [← hasPolesBoundedByDiv_top_right_iff] at h ⊢
  exact h.restrict hk

/-- Composition with the pullback of an isomorphism `M' ⟶ M` on `X` does not change the bounds. -/
@[simp]
theorem hasPolesBoundedByDiv_map_comp_iff {M' : X.Modules} (a : M' ⟶ M) [IsIso a] :
    ((pullback j).map a ≫ φ).HasPolesBoundedByDiv I J ↔ φ.HasPolesBoundedByDiv I J :=
  ⟨fun h ↦ by simpa using h.map_comp (inv a), fun h ↦ h.map_comp a⟩

/-- Composition with the pullback of an isomorphism `N ⟶ N'` on `X` does not change the bounds. -/
@[simp]
theorem hasPolesBoundedByDiv_comp_map_iff {N' : X.Modules} (b : N ⟶ N') [IsIso b] :
    (φ ≫ (pullback j).map b).HasPolesBoundedByDiv I J ↔ φ.HasPolesBoundedByDiv I J :=
  ⟨fun h ↦ by simpa using h.comp_map (inv b), fun h ↦ h.comp_map b⟩

/-- **Zeros along a closed subscheme.** Let the poles of `φ : j^* M ⟶ j^* N` be bounded by `I`, and
let `g : M ⊗ I ⟶ N` be the extension of the product of `φ` with functions in `I`. Suppose that
`N ⊗ J ⟶ N` and `N ⟶ j_* j^* N` are monomorphisms, for instance because `N` is a vector bundle and
`j` is quasi-compact and scheme-theoretically dominant. Then the poles of `φ` are bounded by `I`
divided by `J` if and only if `g` vanishes on `V(J)`. -/
theorem hasPolesBoundedByDiv_iff_pullback_map_eq_zero [Mono (J.tensorSheafι N)]
    [Mono ((pullbackPushforwardAdjunction j).unit.app N)] {g : M ⊗ I.sheaf ⟶ N}
    (hg : (pullback j).map g = (pullback j).map (I.tensorSheafι M) ≫ φ) :
    φ.HasPolesBoundedByDiv I J ↔ (pullback J.subschemeι).map g = 0 := by
  rw [← J.exists_comp_tensorSheafι_eq_iff, hasPolesBoundedByDiv_iff, ← hg]
  exact exists_congr fun v ↦
    ((pullbackPushforwardAdjunction j).map_injective_of_mono_unit_app).eq_iff

/-- Functions in the ideal sheaf `K` of an effective Cartier divisor can be cancelled: if `j` is
flat and `N ⊗ K ⟶ N` is a monomorphism, two morphisms `j^* M ⟶ j^* N` agree if their products with
functions in `K` do. -/
private theorem pullback_map_tensorSheafι_cancel [Flat j] {K : X.IdealSheafData}
    (hK : K.IsEffectiveCartier) [Mono (K.tensorSheafι N)]
    {φ ψ : (pullback j).obj M ⟶ (pullback j).obj N}
    (h : (pullback j).map (K.tensorSheafι M) ≫ φ = (pullback j).map (K.tensorSheafι M) ≫ ψ) :
    φ = ψ := by
  obtain ⟨i, hi⟩ := hasZeroIdeal_iff.mp ((K.hasZeroIdeal_tensorSheafι M).pullback_map j)
  have := (hK.comap j).isEquivalence_tensorRight
  have := K.mono_tensorSheafι_pullback_of_flat j N
  rw [← hi, Category.assoc, Category.assoc, cancel_epi, ← IdealSheafData.tensorSheafι_naturality,
    ← IdealSheafData.tensorSheafι_naturality, cancel_mono] at h
  exact (tensorRight (K.comap j).sheaf).map_injective h

/-- **Cancelling a common divisor.** If `j` is flat, `K` is the ideal sheaf of an effective Cartier
divisor and `N ⊗ K ⟶ N` is a monomorphism, then a bound by `I * K` divided by `J * K` is the same as
a bound by `I` divided by `J`. -/
theorem hasPolesBoundedByDiv_mul_right_iff [Flat j] {K : X.IdealSheafData}
    (hK : K.IsEffectiveCartier) [Mono (K.tensorSheafι N)] :
    φ.HasPolesBoundedByDiv (I * K) (J * K) ↔ φ.HasPolesBoundedByDiv I J := by
  have := IdealSheafData.isIso_sheafMul (I := I) hK
  have := IdealSheafData.isIso_sheafMul (I := J) hK
  have := hK.isEquivalence_tensorRight
  -- Identify `M ⊗ (I * K)` with `(M ⊗ I) ⊗ K` over `M`, and similarly for `N` and `J`.
  obtain ⟨e, he⟩ := hasZeroIdeal_iff.mp ((K.hasZeroIdeal_tensorSheafι (M ⊗ I.sheaf)
    ).comp_of_isIso_sheafMul (I.hasZeroIdeal_tensorSheafι M))
  obtain ⟨e', he'⟩ := hasZeroIdeal_iff.mp ((K.hasZeroIdeal_tensorSheafι (N ⊗ J.sheaf)
    ).comp_of_isIso_sheafMul (J.hasZeroIdeal_tensorSheafι N))
  -- So morphisms `M ⊗ (I * K) ⟶ N ⊗ (J * K)` are the same as morphisms `M ⊗ I ⟶ N ⊗ J`.
  have key (g : M ⊗ I.sheaf ⟶ N ⊗ J.sheaf) :
      (pullback j).map ((e.inv ≫ g ▷ K.sheaf ≫ e'.hom) ≫ (J * K).tensorSheafι N) =
          (pullback j).map ((I * K).tensorSheafι M) ≫ φ ↔
        (pullback j).map (g ≫ J.tensorSheafι N) = (pullback j).map (I.tensorSheafι M) ≫ φ := by
    rw [← cancel_epi ((pullback j).map e.hom), ← Functor.map_comp, ← Functor.map_comp_assoc, he,
      Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, he',
      IdealSheafData.tensorSheafι_naturality_assoc, Functor.map_comp, Functor.map_comp,
      Functor.map_comp, Category.assoc]
    exact ⟨pullback_map_tensorSheafι_cancel hK, fun h ↦ congrArg _ h⟩
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨h, hh⟩ := (tensorRight K.sheaf).map_surjective (e.hom ≫ g ≫ e'.inv)
    -- `(tensorRight K.sheaf).map h` is `h ▷ K.sheaf`, by definition.
    have hh' : h ▷ K.sheaf = e.hom ≫ g ≫ e'.inv := hh
    exact ⟨h, (key h).mp (by simpa [hh'] using hg)⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, (key g).mpr hg⟩

/-- **The bound only depends on the difference of the divisors.** Let `K` and `K'` be ideal sheaves
of effective Cartier divisors. If `I * K = I' * K'` and `J * K = J' * K'`, then a bound by `I`
divided by `J` is the same as a bound by `I'` divided by `J'`. -/
theorem hasPolesBoundedByDiv_iff_of_mul_eq [Flat j] {I' J' K K' : X.IdealSheafData}
    (hK : K.IsEffectiveCartier) (hK' : K'.IsEffectiveCartier) [Mono (K.tensorSheafι N)]
    [Mono (K'.tensorSheafι N)] (hI : I * K = I' * K') (hJ : J * K = J' * K') :
    φ.HasPolesBoundedByDiv I J ↔ φ.HasPolesBoundedByDiv I' J' := by
  rw [← hasPolesBoundedByDiv_mul_right_iff hK, hI, hJ, hasPolesBoundedByDiv_mul_right_iff hK']

/-- **Improving a bound on the poles.** Let the poles of `φ : j^* M ⟶ j^* N` be bounded by `I * J`,
where `j` is flat and `J` is the ideal sheaf of an effective Cartier divisor, and let
`g : M ⊗ (I * J) ⟶ N` be the extension of the product of `φ` with functions in `I * J`. Suppose that
`N ⊗ J ⟶ N` and `N ⟶ j_* j^* N` are monomorphisms, for instance because `N` is a vector bundle and
`j` is quasi-compact and scheme-theoretically dominant. Then the poles of `φ` are bounded by `I` if
and only if `g` vanishes on `V(J)`. -/
theorem hasPolesBoundedBy_iff_pullback_map_eq_zero [Flat j] (hJ : J.IsEffectiveCartier)
    [Mono (J.tensorSheafι N)] [Mono ((pullbackPushforwardAdjunction j).unit.app N)]
    {g : M ⊗ (I * J).sheaf ⟶ N}
    (hg : (pullback j).map g = (pullback j).map ((I * J).tensorSheafι M) ≫ φ) :
    φ.HasPolesBoundedBy I ↔ (pullback J.subschemeι).map g = 0 := by
  rw [← hasPolesBoundedByDiv_iff_pullback_map_eq_zero hg, ← hasPolesBoundedByDiv_top_right_iff,
    ← hasPolesBoundedByDiv_mul_right_iff hJ, ← Scheme.IdealSheafData.one_eq_top, one_mul]

/-- **Poles are bounded by powers.** Let `X` be quasi-compact, `I` a locally finitely generated
ideal sheaf, `U` an open containing the complement of `V(I)` with quasi-compact inclusion, `M` a
module of finite type, and `N` a quasi-coherent module whose sections are determined by their
restrictions to `U`. Then every morphism `M|_U ⟶ N|_U` has poles bounded by `I ^ n` for all
sufficiently large `n`. -/
theorem eventually_hasPolesBoundedBy_pow {U : X.Opens} [CompactSpace X] [QuasiCompact U.ι]
    (hI : ∀ W : X.affineOpens, (I.ideal W).FG) (hU : I.support.compl ≤ U)
    [M.IsFiniteType] [N.IsQuasicoherent]
    [Mono ((pullbackPushforwardAdjunction U.ι).unit.app N)]
    (φ : (pullback U.ι).obj M ⟶ (pullback U.ι).obj N) :
    ∀ᶠ n : ℕ in Filter.atTop, φ.HasPolesBoundedBy (I ^ n) := by
  let adj := pullbackPushforwardAdjunction U.ι
  let u : N ⟶ (pushforward U.ι).obj ((pullback U.ι).obj N) := adj.unit.app N
  -- The cokernel of `N ⟶ j_* j^* N` vanishes on `U`, so a power of `I` annihilates the composite of
  -- the transpose `M ⟶ j_* j^* N` of `φ` with the projection to this cokernel.
  have hQ : IsZero ((cokernel u).restrict U.ι) :=
    ((pullback U.ι).isZero_obj_cokernel_of_epi_map u).of_iso
      ((restrictFunctorIsoPullback U.ι).app _)
  have := isQuasicoherent_pushforward ((pullback U.ι).obj N) U.ι
  obtain ⟨n, hn⟩ := IdealSheafData.exists_tensorSheafι_pow_comp_eq_zero hI hU hQ
    (adj.homEquiv _ _ φ ≫ cokernel.π u)
  refine Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ .mono ?_ (I.pow_le_pow_right hm)⟩
  -- Hence `I ^ n` times the transpose of `φ` factors through `N`.
  rw [← Category.assoc] at hn
  exact hasPolesBoundedBy_iff_exists_comp_unit_eq.mpr ⟨Abelian.monoLift u _ hn,
    Abelian.monoLift_comp u _ hn⟩

end AlgebraicGeometry.Scheme.Modules.Hom
