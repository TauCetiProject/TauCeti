/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.HasZeroIdeal.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Vanishing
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
* `AlgebraicGeometry.Scheme.Modules.Hom.eventually_hasPolesBoundedBy_pow`: under the conditions
  above, the poles are bounded by `I ^ n` for all large `n`.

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
  have h₁ := (pullbackCompIsoOfCommSq sq).inv.naturality a
  have h₂ := (pullbackCompIsoOfCommSq sq).inv.naturality (I.tensorSheafι M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  rw [← cancel_epi ((pullback j').map e.hom), ← Functor.map_comp, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, he, reassoc_of% h₂, ← Functor.map_comp_assoc, ← ha,
    ← reassoc_of% h₁]
  simp

/-- Restriction along `k : V ⟶ U` keeps a bound on the poles. -/
theorem restrict (h : φ.HasPolesBoundedBy I) {V : Scheme.{u}} {k : V ⟶ U} {j' : V ⟶ X}
    (hk : k ≫ j = j') :
    (eqToHom (congrArg (fun i ↦ (pullback i).obj M) hk.symm) ≫
      (pullbackComp k j).inv.app M ≫ (pullback k).map φ ≫ (pullbackComp k j).hom.app N ≫
        eqToHom (congrArg (fun i ↦ (pullback i).obj N) hk)).HasPolesBoundedBy I := by
  subst hk
  refine h.imp fun g hg ↦ ?_
  have h₁ := (pullbackComp k j).inv.naturality g
  have h₂ := (pullbackComp k j).inv.naturality (I.tensorSheafι M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, reassoc_of% h₂,
    ← Functor.map_comp_assoc, ← hg, ← reassoc_of% h₁]
  simp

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
  refine ⟨Abelian.monoLift u _ hn, (adj.homEquiv _ _).injective ?_⟩
  rw [Adjunction.homEquiv_naturality_left, ← Category.comp_id ((pullback U.ι).map _),
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_id]
  exact Abelian.monoLift_comp u _ hn

end AlgebraicGeometry.Scheme.Modules.Hom
