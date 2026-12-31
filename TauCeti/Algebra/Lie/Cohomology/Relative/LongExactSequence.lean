/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Lie.Cohomology.Relative.Map
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import TauCeti.LinearAlgebra.Alternating.Exact

/-!
# The long exact sequence in relative Lie algebra cohomology

Let `L` be a Lie algebra over a commutative ring `R`, `H ⊆ L` a Lie subalgebra, and
`Ad k : L → L` Lie algebra morphisms indexed by `k : K`. Let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short
exact sequence of `L`-modules, given by `f : M₁ →ₗ⁅R,L⁆ M₂` and `g : M₂ →ₗ⁅R,L⁆ M₃`, where each
`Mᵢ` carries linear maps `ρᵢ k` compatible with `Ad k`, and `f` and `g` commute with them.
Composing cochains with `f` and `g` gives a short complex of complexes of `K`-equivariant
`(L, H)`-relative cochains (`TauCeti.LieModule.Cohomology.equivariantRelativeShortComplex`). For a
pair `(𝔤, K)` and `(𝔤, K)`-modules, this is `C(𝔤, K; M₁) ⟶ C(𝔤, K; M₂) ⟶ C(𝔤, K; M₃)`.

Unlike the Chevalley–Eilenberg complexes, these complexes need not form a short exact sequence:
a relative cochain of `M₃` must be lifted to a relative cochain of `M₂`, and so commute with `H`
and the maps `ρ k`. For `H = L`, with no equivariance condition, the relative complex is `M^L` in
degree zero and vanishes in positive degrees; for an extension `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of
trivial modules whose middle term is not trivial, the map `M₂^L ⟶ M₃^L` is not surjective.
The short complex is short exact when `g` has a linear section commuting with the action of `H`
and with the maps `ρ k` (`shortExact_equivariantRelativeShortComplex`): these are the exact
sequences of relative homological algebra, which split over `(H, K)`. For a compact group `K`
acting on `(𝔤, K)`-modules over `ℂ`, averaging a linear section over `K` produces such a section.

Mathlib's homology sequence then gives the long exact sequence

`⋯ ⟶ Hⁱ(L, K; M₁) ⟶ Hⁱ(L, K; M₂) ⟶ Hⁱ(L, K; M₃) ⟶ Hⁱ⁺¹(L, K; M₁) ⟶ ⋯`

of the cohomology of `K`-equivariant `(L, H)`-relative cochains, with connecting maps
`equivariantRelativeδ`. The connecting maps are natural in morphisms of short exact sequences,
also along morphisms of pairs (`equivariantRelativeδ_naturality`), and are computed on cocycles in
the usual way (`equivariantRelativeδ_apply`). The statements follow the long exact sequence in
absolute Lie algebra cohomology, `TauCeti.Algebra.Lie.Cohomology.LongExactSequence`.

## Main definitions

* `TauCeti.LieModule.Cohomology.equivariantRelativeShortComplex`: the short complex of complexes
  of `K`-equivariant `(L, H)`-relative cochains induced by `M₁ ⟶ M₂ ⟶ M₃`.
* `TauCeti.LieModule.Cohomology.equivariantRelativeδ`: the connecting map
  `Hⁱ(L, K; M₃) ⟶ Hʲ(L, K; M₁)`, for `i + 1 = j`.

## Main results

* `TauCeti.LieModule.Cohomology.shortExact_equivariantRelativeShortComplex`: a short exact
  sequence of coefficients with a section commuting with `H` and the maps `ρ k` gives a short
  exact sequence of complexes of `K`-equivariant relative cochains.
* `TauCeti.LieModule.Cohomology.equivariantRelativeCohomology_exact₁`,
  `TauCeti.LieModule.Cohomology.equivariantRelativeCohomology_exact₂`,
  `TauCeti.LieModule.Cohomology.equivariantRelativeCohomology_exact₃`: exactness of the long exact
  sequence at each of its three kinds of terms.
* `TauCeti.LieModule.Cohomology.equivariantRelativeδ_naturality`: naturality of the connecting
  map.
* `TauCeti.LieModule.Cohomology.equivariantRelativeδ_apply`: the connecting map on cocycles.

## References

* G. Hochschild, *Relative homological algebra*, Trans. Amer. Math. Soc. 82 (1956), 246–269.
* A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
  reductive groups*, second edition, Mathematical Surveys and Monographs 67, American
  Mathematical Society, 2000, Chapter I.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §1.3.
-/

public section

open CategoryTheory

namespace TauCeti.LieModule.Cohomology

universe u v w

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {K : Type*} {Ad : K → L →ₗ⁅R⁆ L} {H : LieSubalgebra R L}

/-! ### The short complex of equivariant relative complexes -/

variable {M₁ M₂ M₃ : Type w}
  [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
  [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
  [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]
  {ρ₁ : K → M₁ →ₗ[R] M₁} {ρ₂ : K → M₂ →ₗ[R] M₂} {ρ₃ : K → M₃ →ₗ[R] M₃}
  {hρ₁ : ∀ k x m, ρ₁ k ⁅x, m⁆ = ⁅Ad k x, ρ₁ k m⁆} {hρ₂ : ∀ k x m, ρ₂ k ⁅x, m⁆ = ⁅Ad k x, ρ₂ k m⁆}
  {hρ₃ : ∀ k x m, ρ₃ k ⁅x, m⁆ = ⁅Ad k x, ρ₃ k m⁆}
  {f : M₁ →ₗ⁅R,L⁆ M₂} {g : M₂ →ₗ⁅R,L⁆ M₃}

variable (H) in
/-- The short complex `C(L, K; M₁) ⟶ C(L, K; M₂) ⟶ C(L, K; M₃)` of complexes of `K`-equivariant
`(L, H)`-relative cochains induced by morphisms of `L`-modules `f : M₁ → M₂` and `g : M₂ → M₃`
that commute with the maps `ρ₁ k`, `ρ₂ k`, `ρ₃ k` and satisfy `g ∘ f = 0`: cochains are composed
with `f` and `g`. -/
-- Exposed so that the terms of the short complex are, by definition, the equivariant relative
-- complexes, in the types of the connecting maps. For its maps, use
-- `equivariantRelativeShortComplex_f` and `equivariantRelativeShortComplex_g`.
@[expose, simps X₁ X₂ X₃]
noncomputable def equivariantRelativeShortComplex (hρ₁ : ∀ k x m, ρ₁ k ⁅x, m⁆ = ⁅Ad k x, ρ₁ k m⁆)
    (hρ₂ : ∀ k x m, ρ₂ k ⁅x, m⁆ = ⁅Ad k x, ρ₂ k m⁆) (hρ₃ : ∀ k x m, ρ₃ k ⁅x, m⁆ = ⁅Ad k x, ρ₃ k m⁆)
    (hf : ∀ k m, f (ρ₁ k m) = ρ₂ k (f m))
    (hg : ∀ k m, g (ρ₂ k m) = ρ₃ k (g m)) (hfg : ∀ m, g (f m) = 0) :
    ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) where
  X₁ := equivariantRelativeCochainComplex R M₁ Ad ρ₁ H hρ₁
  X₂ := equivariantRelativeCochainComplex R M₂ Ad ρ₂ H hρ₂
  X₃ := equivariantRelativeCochainComplex R M₃ Ad ρ₃ H hρ₃
  f := equivariantRelativeCochainComplexMap (hρ := hρ₁) (hρ' := hρ₂) (f : M₁ →ₗ[R] M₂) LieHom.id
    id f.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hf
  g := equivariantRelativeCochainComplexMap (hρ := hρ₂) (hρ' := hρ₃) (g : M₂ →ₗ[R] M₃) LieHom.id
    id g.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hg
  zero := by
    refine (equivariantRelativeCochainComplexMap_comp _ _ _ _ _ _ _ _ _ _).trans ?_
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun (ω : equivariantRelativeCochains R M₁ Ad ρ₁ H n) ↦
      Subtype.ext (AlternatingMap.ext fun v ↦ ?_))
    refine (congrArg (fun ω' : L [⋀^Fin n]→ₗ[R] M₃ ↦ ω' v)
      (coe_equivariantRelativeCochainComplexMap_f_apply _ _ _ _ n ω)).trans ?_
    rw [cochainMap_apply]
    -- The right side is the value of the zero morphism of `ModuleCat`, which is `0` by definition.
    exact hfg _

/-- The first map of `equivariantRelativeShortComplex` is the chain map induced by `f`. This is
not a `simp` lemma, so that `coe_equivariantRelativeShortComplex_f_f_apply` applies. -/
theorem equivariantRelativeShortComplex_f (hf : ∀ k m, f (ρ₁ k m) = ρ₂ k (f m))
    (hg : ∀ k m, g (ρ₂ k m) = ρ₃ k (g m)) (hfg : ∀ m, g (f m) = 0) :
    (equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).f =
      equivariantRelativeCochainComplexMap (hρ := hρ₁) (hρ' := hρ₂) (f : M₁ →ₗ[R] M₂)
        LieHom.id id f.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hf :=
  rfl

/-- The second map of `equivariantRelativeShortComplex` is the chain map induced by `g`. This is
not a `simp` lemma, so that `coe_equivariantRelativeShortComplex_g_f_apply` applies. -/
theorem equivariantRelativeShortComplex_g (hf : ∀ k m, f (ρ₁ k m) = ρ₂ k (f m))
    (hg : ∀ k m, g (ρ₂ k m) = ρ₃ k (g m)) (hfg : ∀ m, g (f m) = 0) :
    (equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).g =
      equivariantRelativeCochainComplexMap (hρ := hρ₂) (hρ' := hρ₃) (g : M₂ →ₗ[R] M₃)
        LieHom.id id g.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hg :=
  rfl

/-- In degree `n`, the first map of `equivariantRelativeShortComplex` composes cochains with
`f`. -/
@[simp]
theorem coe_equivariantRelativeShortComplex_f_f_apply (hf : ∀ k m, f (ρ₁ k m) = ρ₂ k (f m))
    (hg : ∀ k m, g (ρ₂ k m) = ρ₃ k (g m)) (hfg : ∀ m, g (f m) = 0) (n : ℕ)
    (ω : equivariantRelativeCochains R M₁ Ad ρ₁ H n) :
    Subtype.val (α := L [⋀^Fin n]→ₗ[R] M₂)
        (((equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).f.f n).hom ω) =
      (f : M₁ →ₗ[R] M₂).compAlternatingMap ω :=
  (coe_equivariantRelativeCochainComplexMap_f_apply _ _ _ _ n ω).trans <|
    congrFun (coe_cochainMap_lieHomId _ n) _

/-- In degree `n`, the second map of `equivariantRelativeShortComplex` composes cochains with
`g`. -/
@[simp]
theorem coe_equivariantRelativeShortComplex_g_f_apply (hf : ∀ k m, f (ρ₁ k m) = ρ₂ k (f m))
    (hg : ∀ k m, g (ρ₂ k m) = ρ₃ k (g m)) (hfg : ∀ m, g (f m) = 0) (n : ℕ)
    (ω : equivariantRelativeCochains R M₂ Ad ρ₂ H n) :
    Subtype.val (α := L [⋀^Fin n]→ₗ[R] M₃)
        (((equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).g.f n).hom ω) =
      (g : M₂ →ₗ[R] M₃).compAlternatingMap ω :=
  (coe_equivariantRelativeCochainComplexMap_f_apply _ _ _ _ n ω).trans <|
    congrFun (coe_cochainMap_lieHomId _ n) _

/-- **Short exactness for split coefficient sequences.** Let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short
exact sequence of `L`-modules compatible with the maps `ρ`, and let `s : M₃ → M₂` be a linear
section of `g` commuting with the action of `H` and with the maps `ρ k`. Then the induced short
complex of complexes of `K`-equivariant `(L, H)`-relative cochains is short exact. -/
theorem shortExact_equivariantRelativeShortComplex (hf : ∀ k m, f (ρ₁ k m) = ρ₂ k (f m))
    (hg : ∀ k m, g (ρ₂ k m) = ρ₃ k (g m)) (hf_inj : Function.Injective f)
    (hfg : Function.Exact f g) (s : M₃ →ₗ[R] M₂) (hgs : ∀ m, g (s m) = m)
    (hsH : ∀ y ∈ H, ∀ m, s ⁅y, m⁆ = ⁅y, s m⁆) (hsρ : ∀ k m, s (ρ₃ k m) = ρ₂ k (s m)) :
    (equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg.apply_apply_eq_zero).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ by
    -- By definition, the terms of `S` are the complexes `equivariantRelativeCochainComplex`, whose
    -- modules in degree `n` are `equivariantRelativeCochains _ _ _ _ _ n` (`cochainSubcomplex_X`).
    -- So below, elements of `S.X₁.X n`, `S.X₂.X n` and `S.X₃.X n` are treated as such cochains.
    set S := equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg.apply_apply_eq_zero
    have hf' (ω : equivariantRelativeCochains R M₁ Ad ρ₁ H n) :
        Subtype.val (α := L [⋀^Fin n]→ₗ[R] M₂) ((S.f.f n).hom ω) =
          (f : M₁ →ₗ[R] M₂).compAlternatingMap ω :=
      coe_equivariantRelativeShortComplex_f_f_apply hf hg _ n ω
    have hg' (ω : equivariantRelativeCochains R M₂ Ad ρ₂ H n) :
        Subtype.val (α := L [⋀^Fin n]→ₗ[R] M₃) ((S.g.f n).hom ω) =
          (g : M₂ →ₗ[R] M₃).compAlternatingMap ω :=
      coe_equivariantRelativeShortComplex_g_f_apply hf hg _ n ω
    have hinj : Function.Injective (S.f.f n).hom :=
      fun (ω ω' : equivariantRelativeCochains R M₁ Ad ρ₁ H n) h ↦ Subtype.ext <|
        LinearMap.compAlternatingMap_injective hf_inj <| (hf' ω).symm.trans <|
          (congrArg (Subtype.val (α := L [⋀^Fin n]→ₗ[R] M₂)) h).trans (hf' ω')
    have hsurj : Function.Surjective (S.g.f n).hom :=
      fun (ω : equivariantRelativeCochains R M₃ Ad ρ₃ H n) ↦
        ⟨(⟨s.compAlternatingMap ω.val,
          compAlternatingMap_mem_equivariantRelativeCochains hsH hsρ ω.property⟩ :
            equivariantRelativeCochains R M₂ Ad ρ₂ H n),
          Subtype.ext <| (hg' _).trans <| AlternatingMap.ext fun v ↦ by simp [hgs]⟩
    have hexact : Function.Exact (S.f.f n).hom (S.g.f n).hom := by
      intro (ω : equivariantRelativeCochains R M₂ Ad ρ₂ H n)
      refine ⟨fun hω ↦ ?_, ?_⟩
      · have hω' : (g : M₂ →ₗ[R] M₃).compAlternatingMap ω.val = 0 :=
          (hg' ω).symm.trans (congrArg (Subtype.val (α := L [⋀^Fin n]→ₗ[R] M₃)) hω)
        obtain ⟨ω₁, hω₁⟩ := (LinearMap.exact_compAlternatingMap (M := L) hf_inj hfg ω.val).mp hω'
        have hmem : ω₁ ∈ equivariantRelativeCochains R M₁ Ad ρ₁ H n :=
          (compAlternatingMap_mem_equivariantRelativeCochains_iff hf_inj
            (fun y _ m ↦ f.map_lie y m) hf).mp (hω₁ ▸ ω.property)
        exact ⟨(⟨ω₁, hmem⟩ : equivariantRelativeCochains R M₁ Ad ρ₁ H n),
          Subtype.ext ((hf' _).trans hω₁)⟩
      · rintro ⟨(ω₁ : equivariantRelativeCochains R M₁ Ad ρ₁ H n), rfl⟩
        refine Subtype.ext <| (hg' _).trans <| AlternatingMap.ext fun v ↦ ?_
        rw [LinearMap.compAlternatingMap_apply, hf']
        exact hfg.apply_apply_eq_zero _
    exact ModuleCat.shortComplex_shortExact _ hexact hinj hsurj

/-! ### The long exact sequence -/

section LongExactSequence

variable {hf : ∀ k m, f (ρ₁ k m) = ρ₂ k (f m)} {hg : ∀ k m, g (ρ₂ k m) = ρ₃ k (g m)}
  {hfg : ∀ m, g (f m) = 0}
  (hX : (equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).ShortExact)

/-- The connecting map `Hⁱ(L, K; M₃) ⟶ Hʲ(L, K; M₁)` in the cohomology of `K`-equivariant
`(L, H)`-relative cochains, attached to a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of
coefficients whose complexes of relative cochains form a short exact sequence, for `i + 1 = j`. -/
noncomputable abbrev equivariantRelativeδ (i j : ℕ) (hij : i + 1 = j) :
    equivariantRelativeCohomology R M₃ Ad ρ₃ H hρ₃ i ⟶
      equivariantRelativeCohomology R M₁ Ad ρ₁ H hρ₁ j :=
  hX.δ i j hij

include hX

/-- Exactness of `Hⁱ(L, K; M₃) ⟶ Hʲ(L, K; M₁) ⟶ Hʲ(L, K; M₂)`, for `i + 1 = j`. -/
theorem equivariantRelativeCohomology_exact₁ {i j : ℕ} (hij : i + 1 = j) :
    Function.Exact (equivariantRelativeδ hX i j hij).hom
      (equivariantRelativeCohomologyMap (H := H) (hρ := hρ₁) (hρ' := hρ₂) (f : M₁ →ₗ[R] M₂)
        LieHom.id id f.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hf j).hom := by
  rw [equivariantRelativeCohomologyMap_def (f : M₁ →ₗ[R] M₂) LieHom.id id f.map_lie_lieHomId
    (fun _ hx ↦ hx) (fun _ _ ↦ rfl), ← equivariantRelativeShortComplex_f (hρ₃ := hρ₃) hf hg hfg]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hX.homology_exact₁ i j hij)

/-- Exactness of `Hⁱ(L, K; M₁) ⟶ Hⁱ(L, K; M₂) ⟶ Hⁱ(L, K; M₃)`. -/
theorem equivariantRelativeCohomology_exact₂ (i : ℕ) :
    Function.Exact
      (equivariantRelativeCohomologyMap (H := H) (hρ := hρ₁) (hρ' := hρ₂) (f : M₁ →ₗ[R] M₂)
        LieHom.id id f.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hf i).hom
      (equivariantRelativeCohomologyMap (H := H) (hρ := hρ₂) (hρ' := hρ₃) (g : M₂ →ₗ[R] M₃)
        LieHom.id id g.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hg i).hom := by
  rw [equivariantRelativeCohomologyMap_def (f : M₁ →ₗ[R] M₂) LieHom.id id f.map_lie_lieHomId
    (fun _ hx ↦ hx) (fun _ _ ↦ rfl),
    equivariantRelativeCohomologyMap_def (g : M₂ →ₗ[R] M₃) LieHom.id id g.map_lie_lieHomId
      (fun _ hx ↦ hx) (fun _ _ ↦ rfl), ← equivariantRelativeShortComplex_f (hρ₃ := hρ₃) hf hg hfg,
    ← equivariantRelativeShortComplex_g (hρ₁ := hρ₁) hf hg hfg]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hX.homology_exact₂ i)

/-- Exactness of `Hⁱ(L, K; M₂) ⟶ Hⁱ(L, K; M₃) ⟶ Hʲ(L, K; M₁)`, for `i + 1 = j`. -/
theorem equivariantRelativeCohomology_exact₃ {i j : ℕ} (hij : i + 1 = j) :
    Function.Exact
      (equivariantRelativeCohomologyMap (H := H) (hρ := hρ₂) (hρ' := hρ₃) (g : M₂ →ₗ[R] M₃)
        LieHom.id id g.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hg i).hom
      (equivariantRelativeδ hX i j hij).hom := by
  rw [equivariantRelativeCohomologyMap_def (g : M₂ →ₗ[R] M₃) LieHom.id id g.map_lie_lieHomId
    (fun _ hx ↦ hx) (fun _ _ ↦ rfl), ← equivariantRelativeShortComplex_g (hρ₁ := hρ₁) hf hg hfg]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hX.homology_exact₃ i j hij)

open Limits in
/-- The connecting map `Hⁿ(L, K; M₃) ⟶ Hⁿ⁺¹(L, K; M₁)` is surjective when `Hⁿ⁺¹(L, K; M₂)`
vanishes. -/
theorem epi_equivariantRelativeδ_of_isZero (n : ℕ)
    (h : IsZero (equivariantRelativeCohomology R M₂ Ad ρ₂ H hρ₂ (n + 1))) :
    Epi (equivariantRelativeδ hX n (n + 1) rfl) :=
  hX.epi_δ n (n + 1) rfl h

open Limits in
/-- The connecting map `Hⁿ(L, K; M₃) ⟶ Hⁿ⁺¹(L, K; M₁)` is injective when `Hⁿ(L, K; M₂)`
vanishes. -/
theorem mono_equivariantRelativeδ_of_isZero (n : ℕ)
    (h : IsZero (equivariantRelativeCohomology R M₂ Ad ρ₂ H hρ₂ n)) :
    Mono (equivariantRelativeδ hX n (n + 1) rfl) :=
  hX.mono_δ n (n + 1) rfl h

open Limits in
/-- The connecting map `Hⁿ(L, K; M₃) ⟶ Hⁿ⁺¹(L, K; M₁)` is an isomorphism when `Hⁿ(L, K; M₂)`
and `Hⁿ⁺¹(L, K; M₂)` vanish. -/
theorem isIso_equivariantRelativeδ_of_isZero (n : ℕ)
    (h : IsZero (equivariantRelativeCohomology R M₂ Ad ρ₂ H hρ₂ n))
    (hs : IsZero (equivariantRelativeCohomology R M₂ Ad ρ₂ H hρ₂ (n + 1))) :
    IsIso (equivariantRelativeδ hX n (n + 1) rfl) :=
  hX.isIso_δ n (n + 1) rfl h hs

omit hX in
/-- The connecting map is natural in morphisms of pairs and of short exact sequences of
coefficients. Let `φ : L' → L` carry `H'` into `H` and intertwine `Ad' k` with `Ad (κ k)`, and let
`a`, `b`, `c` be linear maps from `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` to a short exact sequence
`0 ⟶ N₁ ⟶ N₂ ⟶ N₃ ⟶ 0` of `L'`-modules, commuting with the maps of the sequences and intertwining
the actions along `φ` and the maps `ρ (κ k)` and `σ k`. Then `equivariantRelativeδ` commutes with
the maps induced by `a` and `c`. For `φ = LieHom.id` and `κ = id` this is naturality in the
coefficients. -/
theorem equivariantRelativeδ_naturality {L' : Type v} [LieRing L'] [LieAlgebra R L']
    {K' : Type*} {Ad' : K' → L' →ₗ⁅R⁆ L'} {H' : LieSubalgebra R L'} {N₁ N₂ N₃ : Type w}
    [AddCommGroup N₁] [Module R N₁] [LieRingModule L' N₁] [LieModule R L' N₁]
    [AddCommGroup N₂] [Module R N₂] [LieRingModule L' N₂] [LieModule R L' N₂]
    [AddCommGroup N₃] [Module R N₃] [LieRingModule L' N₃] [LieModule R L' N₃]
    {σ₁ : K' → N₁ →ₗ[R] N₁} {σ₂ : K' → N₂ →ₗ[R] N₂} {σ₃ : K' → N₃ →ₗ[R] N₃}
    {hσ₁ : ∀ k x m, σ₁ k ⁅x, m⁆ = ⁅Ad' k x, σ₁ k m⁆}
    {hσ₂ : ∀ k x m, σ₂ k ⁅x, m⁆ = ⁅Ad' k x, σ₂ k m⁆}
    {hσ₃ : ∀ k x m, σ₃ k ⁅x, m⁆ = ⁅Ad' k x, σ₃ k m⁆}
    {f' : N₁ →ₗ⁅R,L'⁆ N₂} {g' : N₂ →ₗ⁅R,L'⁆ N₃} {hf' : ∀ k m, f' (σ₁ k m) = σ₂ k (f' m)}
    {hg' : ∀ k m, g' (σ₂ k m) = σ₃ k (g' m)} {hfg' : ∀ m, g' (f' m) = 0}
    (hX : (equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).ShortExact)
    (hX' : (equivariantRelativeShortComplex H' hσ₁ hσ₂ hσ₃ hf' hg' hfg').ShortExact)
    (φ : L' →ₗ⁅R⁆ L) (κ : K' → K) (hφ : ∀ x ∈ H', φ x ∈ H)
    (hAd : ∀ k x, φ (Ad' k x) = Ad (κ k) (φ x))
    (a : M₁ →ₗ[R] N₁) (b : M₂ →ₗ[R] N₂) (c : M₃ →ₗ[R] N₃)
    (ha_lie : ∀ x m, a ⁅φ x, m⁆ = ⁅x, a m⁆) (hb_lie : ∀ x m, b ⁅φ x, m⁆ = ⁅x, b m⁆)
    (hc_lie : ∀ x m, c ⁅φ x, m⁆ = ⁅x, c m⁆)
    (ha : ∀ k m, a (ρ₁ (κ k) m) = σ₁ k (a m)) (hb : ∀ k m, b (ρ₂ (κ k) m) = σ₂ k (b m))
    (hc : ∀ k m, c (ρ₃ (κ k) m) = σ₃ k (c m))
    (hab : ∀ m, f' (a m) = b (f m)) (hbc : ∀ m, g' (b m) = c (g m)) (i j : ℕ) (hij : i + 1 = j) :
    equivariantRelativeδ hX i j hij ≫
        equivariantRelativeCohomologyMap (hρ := hρ₁) (hρ' := hσ₁) a φ κ ha_lie hφ hAd ha j =
      equivariantRelativeCohomologyMap (hρ := hρ₃) (hρ' := hσ₃) c φ κ hc_lie hφ hAd hc i ≫
        equivariantRelativeδ hX' i j hij := by
  let ψ : equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg ⟶
      equivariantRelativeShortComplex H' hσ₁ hσ₂ hσ₃ hf' hg' hfg' :=
    { τ₁ := equivariantRelativeCochainComplexMap (hρ := hρ₁) (hρ' := hσ₁) a φ κ ha_lie hφ hAd ha
      τ₂ := equivariantRelativeCochainComplexMap (hρ := hρ₂) (hρ' := hσ₂) b φ κ hb_lie hφ hAd hb
      τ₃ := equivariantRelativeCochainComplexMap (hρ := hρ₃) (hρ' := hσ₃) c φ κ hc_lie hφ hAd hc
      comm₁₂ := by
        rw [equivariantRelativeShortComplex_f, equivariantRelativeShortComplex_f]
        exact equivariantRelativeCochainComplexMap_comp_eq_comp ha_lie hφ hAd ha
          f'.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hf' f.map_lie_lieHomId
          (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hf hb_lie hφ hAd hb (LinearMap.ext hab) rfl
      comm₂₃ := by
        rw [equivariantRelativeShortComplex_g, equivariantRelativeShortComplex_g]
        exact equivariantRelativeCochainComplexMap_comp_eq_comp hb_lie hφ hAd hb
          g'.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hg' g.map_lie_lieHomId
          (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hg hc_lie hφ hAd hc (LinearMap.ext hbc) rfl }
  rw [equivariantRelativeCohomologyMap_def a φ κ ha_lie hφ hAd,
    equivariantRelativeCohomologyMap_def c φ κ hc_lie hφ hAd]
  exact HomologicalComplex.HomologySequence.δ_naturality ψ hX hX' i j hij

end LongExactSequence

/-! ### The connecting map on cocycles -/

section Cocycles

variable {hf : ∀ k m, f (ρ₁ k m) = ρ₂ k (f m)} {hg : ∀ k m, g (ρ₂ k m) = ρ₃ k (g m)}
  {hfg : ∀ m, g (f m) = 0}
  (hX : (equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).ShortExact)

/-- In the short complex of `K`-equivariant `(L, H)`-relative cochains, the image of an
`(i + 1)`-cochain `x` of `M₁` is the differential of an `i`-cochain `y` of `M₂` exactly when
`f ∘ x = d y` as alternating maps. -/
theorem equivariantRelativeShortComplex_f_f_apply_eq_d_iff {i : ℕ}
    {x : equivariantRelativeCochains R M₁ Ad ρ₁ H (i + 1)}
    {y : equivariantRelativeCochains R M₂ Ad ρ₂ H i} :
    ((equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).f.f (i + 1)).hom x =
        ((equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).X₂.d i (i + 1)).hom y ↔
      (f : M₁ →ₗ[R] M₂).compAlternatingMap x.val = d R L M₂ i y.val := by
  -- By definition, `X₂` is `equivariantRelativeCochainComplex R M₂ Ad ρ₂ H hρ₂`, whose module in
  -- degree `i + 1` is `equivariantRelativeCochains R M₂ Ad ρ₂ H (i + 1)` (`cochainSubcomplex_X`).
  have hx := coe_equivariantRelativeShortComplex_f_f_apply (hρ₁ := hρ₁) (hρ₂ := hρ₂) (hρ₃ := hρ₃)
    hf hg hfg (i + 1) x
  have hy := coe_cochainSubcomplex_d_succ_apply _
    (fun _ _ ↦ d_mem_equivariantRelativeCochains hρ₂) i y
  exact ⟨fun h ↦ hx.symm.trans ((congrArg Subtype.val h).trans hy),
    fun h ↦ Subtype.ext (hx.trans (h.trans hy.symm))⟩

/-- The connecting map on cocycles. Let `z` be an `i`-cocycle of `M₃`, `y` an `i`-cochain of `M₂`
lifting `z`, and `x` an `(i + 1)`-cochain of `M₁` whose image in `M₂` is the differential of `y`,
all `K`-equivariant and `(L, H)`-relative. Then `x` is a cocycle, and the connecting map sends the
class of `z` to the class of `x`. -/
theorem equivariantRelativeδ_apply {i : ℕ} (z : equivariantRelativeCochains R M₃ Ad ρ₃ H i)
    (hz : d R L M₃ i z.val = 0) (y : equivariantRelativeCochains R M₂ Ad ρ₂ H i)
    (hy : (g : M₂ →ₗ[R] M₃).compAlternatingMap y.val = z.val)
    (x : equivariantRelativeCochains R M₁ Ad ρ₁ H (i + 1))
    (hx : (f : M₁ →ₗ[R] M₂).compAlternatingMap x.val = d R L M₂ i y.val) :
    (equivariantRelativeδ hX i (i + 1) rfl).hom
        (((equivariantRelativeCochainComplex R M₃ Ad ρ₃ H hρ₃).homologyπ i).hom
          ((equivariantRelativeCochainComplex R M₃ Ad ρ₃ H hρ₃).moduleCatCyclesMk z (i + 1)
            (by simp) (Subtype.ext ((coe_cochainSubcomplex_d_succ_apply _ _ i z).trans hz)))) =
      ((equivariantRelativeCochainComplex R M₁ Ad ρ₁ H hρ₁).homologyπ (i + 1)).hom
        ((equivariantRelativeCochainComplex R M₁ Ad ρ₁ H hρ₁).moduleCatCyclesMk x (i + 2)
          (by simp) (hX.d_eq_zero_of_f_eq_d_apply i (i + 1) y x
            (equivariantRelativeShortComplex_f_f_apply_eq_d_iff.mpr hx) (i + 2))) := by
  -- Elements of `X₃` in degree `i` are, by definition, the cochains
  -- `equivariantRelativeCochains R M₃ Ad ρ₃ H i` (`cochainSubcomplex_X`).
  have hy' : ((equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).g.f i).hom y = z :=
    Subtype.ext ((coe_equivariantRelativeShortComplex_g_f_apply hf hg hfg i y).trans hy)
  exact hX.moduleCat_δ_homologyπ i (i + 1) rfl _ y
    (hy'.trans ((equivariantRelativeCochainComplex R M₃ Ad ρ₃ H hρ₃).iCycles_moduleCatCyclesMk
      i z _ _ _).symm) _
    ((congrArg ((equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).f.f (i + 1)).hom
      ((equivariantRelativeCochainComplex R M₁ Ad ρ₁ H hρ₁).iCycles_moduleCatCyclesMk
        (i + 1) x _ _ _)).trans (equivariantRelativeShortComplex_f_f_apply_eq_d_iff.mpr hx))

end Cocycles

end TauCeti.LieModule.Cohomology
