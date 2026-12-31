/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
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
`equivariantRelativeδ`. The connecting maps are natural in morphisms of short exact sequences
(`equivariantRelativeδ_naturality`) and are computed on cocycles in the usual way
(`equivariantRelativeδ_apply`). The statements follow the long exact sequence in absolute Lie
algebra cohomology, `TauCeti.Algebra.Lie.Cohomology.LongExactSequence`.

## Main definitions

* `TauCeti.LieModule.Cohomology.equivariantRelativeShortComplex`: the short complex of complexes
  of `K`-equivariant `(L, H)`-relative cochains induced by `M₁ ⟶ M₂ ⟶ M₃`.
* `TauCeti.LieModule.Cohomology.equivariantRelativeδ`: the connecting map
  `Hⁱ(L, K; M₃) ⟶ Hʲ(L, K; M₁)`, for `i + 1 = j`.

## Main results

* `TauCeti.LieModule.Cohomology.compAlternatingMap_mem_equivariantRelativeCochains`,
  `TauCeti.LieModule.Cohomology.compAlternatingMap_mem_equivariantRelativeCochains_iff`:
  composing with a coefficient map commuting with `H` and the maps `ρ k` preserves, and along an
  injective map reflects, `K`-equivariant relative cochains.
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

/-! ### Composing equivariant relative cochains with coefficient maps -/

section Membership

variable {M M' : Type*}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup M'] [Module R M'] [LieRingModule L M'] [LieModule R L M']
  {ρ : K → M →ₗ[R] M} {ρ' : K → M' →ₗ[R] M'} {e : M →ₗ[R] M'} {n : ℕ}
  {ω : L [⋀^Fin n]→ₗ[R] M}

/-- Composing with a coefficient map `e` preserves `K`-equivariant `(L, H)`-relative cochains when
`e` commutes with the action of `H` and with the maps `ρ k`. Unlike
`cochainMap_mem_equivariantRelativeCochains`, `e` need not commute with the action of all of `L`. -/
theorem compAlternatingMap_mem_equivariantRelativeCochains
    (he : ∀ y ∈ H, ∀ m, e ⁅y, m⁆ = ⁅y, e m⁆) (hρ : ∀ k m, e (ρ k m) = ρ' k (e m))
    (hω : ω ∈ equivariantRelativeCochains R M Ad ρ H n) :
    e.compAlternatingMap ω ∈ equivariantRelativeCochains R M' Ad ρ' H n := by
  obtain ⟨hrel, heq⟩ := mem_equivariantRelativeCochains_iff.mp hω
  obtain ⟨hhor, hinv⟩ := mem_relativeCochains_iff.mp hrel
  refine mem_equivariantRelativeCochains_iff.mpr
    ⟨mem_relativeCochains_iff.mpr ⟨fun v i hi ↦ ?_, fun y hy ↦ ?_⟩, fun k v ↦ ?_⟩
  · rw [LinearMap.compAlternatingMap_apply, hhor v i hi, map_zero]
  · simpa [hinv y hy] using AlternatingMap.compLinearMap_lie_eq_compAlternatingMap_lie
      (g := LinearMap.id) (fun _ ↦ rfl) (he y hy) (ω := e.compAlternatingMap ω) (ω' := ω) (by simp)
  · rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, heq k v, hρ]

/-- Along an injective coefficient map `e` commuting with the action of `H` and with the maps
`ρ k`, a cochain is a `K`-equivariant `(L, H)`-relative cochain exactly when its composite with
`e` is one. -/
theorem compAlternatingMap_mem_equivariantRelativeCochains_iff (he_inj : Function.Injective e)
    (he : ∀ y ∈ H, ∀ m, e ⁅y, m⁆ = ⁅y, e m⁆) (hρ : ∀ k m, e (ρ k m) = ρ' k (e m)) :
    e.compAlternatingMap ω ∈ equivariantRelativeCochains R M' Ad ρ' H n ↔
      ω ∈ equivariantRelativeCochains R M Ad ρ H n := by
  refine ⟨fun h ↦ ?_, compAlternatingMap_mem_equivariantRelativeCochains he hρ⟩
  obtain ⟨hrel, heq⟩ := mem_equivariantRelativeCochains_iff.mp h
  obtain ⟨hhor, hinv⟩ := mem_relativeCochains_iff.mp hrel
  refine mem_equivariantRelativeCochains_iff.mpr
    ⟨mem_relativeCochains_iff.mpr ⟨fun v i hi ↦ he_inj ?_, fun y hy ↦ ?_⟩, fun k v ↦ he_inj ?_⟩
  · simpa using hhor v i hi
  · refine LinearMap.compAlternatingMap_injective he_inj ?_
    simpa [hinv y hy] using (AlternatingMap.compLinearMap_lie_eq_compAlternatingMap_lie
      (g := LinearMap.id) (fun _ ↦ rfl) (he y hy) (ω := e.compAlternatingMap ω) (ω' := ω)
      (by simp)).symm
  · simpa [hρ] using heq k v

end Membership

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
-- complexes, in the types of the connecting maps.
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
    (fun _ hx ↦ hx) (fun _ _ ↦ rfl)]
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
      (fun _ hx ↦ hx) (fun _ _ ↦ rfl)]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hX.homology_exact₂ i)

/-- Exactness of `Hⁱ(L, K; M₂) ⟶ Hⁱ(L, K; M₃) ⟶ Hʲ(L, K; M₁)`, for `i + 1 = j`. -/
theorem equivariantRelativeCohomology_exact₃ {i j : ℕ} (hij : i + 1 = j) :
    Function.Exact
      (equivariantRelativeCohomologyMap (H := H) (hρ := hρ₂) (hρ' := hρ₃) (g : M₂ →ₗ[R] M₃)
        LieHom.id id g.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hg i).hom
      (equivariantRelativeδ hX i j hij).hom := by
  rw [equivariantRelativeCohomologyMap_def (g : M₂ →ₗ[R] M₃) LieHom.id id g.map_lie_lieHomId
    (fun _ hx ↦ hx) (fun _ _ ↦ rfl)]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hX.homology_exact₃ i j hij)

open Limits in
/-- The connecting map `Hⁿ(L, K; M₃) ⟶ Hⁿ⁺¹(L, K; M₁)` is surjective when `Hⁿ⁺¹(L, K; M₂)`
vanishes. -/
theorem epi_equivariantRelativeδ_of_isZero (n : ℕ)
    (h : IsZero (equivariantRelativeCohomology R M₂ Ad ρ₂ H hρ₂ (n + 1))) :
    Epi (equivariantRelativeδ hX n (n + 1) rfl) :=
  ShortComplex.SnakeInput.epi_δ _ h

open Limits in
/-- The connecting map `Hⁿ(L, K; M₃) ⟶ Hⁿ⁺¹(L, K; M₁)` is injective when `Hⁿ(L, K; M₂)`
vanishes. -/
theorem mono_equivariantRelativeδ_of_isZero (n : ℕ)
    (h : IsZero (equivariantRelativeCohomology R M₂ Ad ρ₂ H hρ₂ n)) :
    Mono (equivariantRelativeδ hX n (n + 1) rfl) :=
  ShortComplex.SnakeInput.mono_δ _ h

open Limits in
/-- The connecting map `Hⁿ(L, K; M₃) ⟶ Hⁿ⁺¹(L, K; M₁)` is an isomorphism when `Hⁿ(L, K; M₂)`
and `Hⁿ⁺¹(L, K; M₂)` vanish. -/
theorem isIso_equivariantRelativeδ_of_isZero (n : ℕ)
    (h : IsZero (equivariantRelativeCohomology R M₂ Ad ρ₂ H hρ₂ n))
    (hs : IsZero (equivariantRelativeCohomology R M₂ Ad ρ₂ H hρ₂ (n + 1))) :
    IsIso (equivariantRelativeδ hX n (n + 1) rfl) :=
  ShortComplex.SnakeInput.isIso_δ _ h hs

omit hX in
/-- The connecting map is natural in morphisms of short exact sequences of coefficients: given
morphisms `a`, `b`, `c` of `L`-modules from `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` to `0 ⟶ N₁ ⟶ N₂ ⟶ N₃ ⟶ 0`,
commuting with the maps of the sequences and with the maps `ρ k` and `σ k`, `equivariantRelativeδ`
commutes with the maps induced by `a` and `c`. -/
theorem equivariantRelativeδ_naturality {N₁ N₂ N₃ : Type w}
    [AddCommGroup N₁] [Module R N₁] [LieRingModule L N₁] [LieModule R L N₁]
    [AddCommGroup N₂] [Module R N₂] [LieRingModule L N₂] [LieModule R L N₂]
    [AddCommGroup N₃] [Module R N₃] [LieRingModule L N₃] [LieModule R L N₃]
    {σ₁ : K → N₁ →ₗ[R] N₁} {σ₂ : K → N₂ →ₗ[R] N₂} {σ₃ : K → N₃ →ₗ[R] N₃}
    {hσ₁ : ∀ k x m, σ₁ k ⁅x, m⁆ = ⁅Ad k x, σ₁ k m⁆} {hσ₂ : ∀ k x m, σ₂ k ⁅x, m⁆ = ⁅Ad k x, σ₂ k m⁆}
    {hσ₃ : ∀ k x m, σ₃ k ⁅x, m⁆ = ⁅Ad k x, σ₃ k m⁆}
    {f' : N₁ →ₗ⁅R,L⁆ N₂} {g' : N₂ →ₗ⁅R,L⁆ N₃} {hf' : ∀ k m, f' (σ₁ k m) = σ₂ k (f' m)}
    {hg' : ∀ k m, g' (σ₂ k m) = σ₃ k (g' m)} {hfg' : ∀ m, g' (f' m) = 0}
    (hX : (equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).ShortExact)
    (hX' : (equivariantRelativeShortComplex H hσ₁ hσ₂ hσ₃ hf' hg' hfg').ShortExact)
    (a : M₁ →ₗ⁅R,L⁆ N₁) (b : M₂ →ₗ⁅R,L⁆ N₂) (c : M₃ →ₗ⁅R,L⁆ N₃)
    (ha : ∀ k m, a (ρ₁ k m) = σ₁ k (a m)) (hb : ∀ k m, b (ρ₂ k m) = σ₂ k (b m))
    (hc : ∀ k m, c (ρ₃ k m) = σ₃ k (c m))
    (hab : ∀ m, f' (a m) = b (f m)) (hbc : ∀ m, g' (b m) = c (g m)) (i j : ℕ) (hij : i + 1 = j) :
    equivariantRelativeδ hX i j hij ≫
        equivariantRelativeCohomologyMap (H := H) (hρ := hρ₁) (hρ' := hσ₁) (a : M₁ →ₗ[R] N₁)
          LieHom.id id a.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) ha j =
      equivariantRelativeCohomologyMap (H := H) (hρ := hρ₃) (hρ' := hσ₃) (c : M₃ →ₗ[R] N₃)
          LieHom.id id c.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hc i ≫
        equivariantRelativeδ hX' i j hij := by
  let φ : equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg ⟶
      equivariantRelativeShortComplex H hσ₁ hσ₂ hσ₃ hf' hg' hfg' :=
    { τ₁ := equivariantRelativeCochainComplexMap (hρ := hρ₁) (hρ' := hσ₁) (a : M₁ →ₗ[R] N₁)
        LieHom.id id a.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) ha
      τ₂ := equivariantRelativeCochainComplexMap (hρ := hρ₂) (hρ' := hσ₂) (b : M₂ →ₗ[R] N₂)
        LieHom.id id b.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hb
      τ₃ := equivariantRelativeCochainComplexMap (hρ := hρ₃) (hρ' := hσ₃) (c : M₃ →ₗ[R] N₃)
        LieHom.id id c.map_lie_lieHomId (fun _ hx ↦ hx) (fun _ _ ↦ rfl) hc
      comm₁₂ := ?_
      comm₂₃ := ?_ }
  · rw [equivariantRelativeCohomologyMap_def (a : M₁ →ₗ[R] N₁) LieHom.id id a.map_lie_lieHomId
      (fun _ hx ↦ hx) (fun _ _ ↦ rfl),
      equivariantRelativeCohomologyMap_def (c : M₃ →ₗ[R] N₃) LieHom.id id c.map_lie_lieHomId
        (fun _ hx ↦ hx) (fun _ _ ↦ rfl)]
    exact HomologicalComplex.HomologySequence.δ_naturality φ hX hX' i j hij
  · refine (equivariantRelativeCochainComplexMap_comp _ _ _ _ _ _ _ _ _ _).trans <|
      Eq.trans ?_ (equivariantRelativeCochainComplexMap_comp _ _ _ _ _ _ _ _ _ _).symm
    congr 1
    exact LinearMap.ext hab
  · refine (equivariantRelativeCochainComplexMap_comp _ _ _ _ _ _ _ _ _ _).trans <|
      Eq.trans ?_ (equivariantRelativeCochainComplexMap_comp _ _ _ _ _ _ _ _ _ _).symm
    congr 1
    exact LinearMap.ext hbc

end LongExactSequence

/-! ### The connecting map on cocycles -/

section Cocycles

variable {hf : ∀ k m, f (ρ₁ k m) = ρ₂ k (f m)} {hg : ∀ k m, g (ρ₂ k m) = ρ₃ k (g m)}
  {hfg : ∀ m, g (f m) = 0}
  (hX : (equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).ShortExact)

include hX

/-- In a short exact sequence of complexes of `K`-equivariant `(L, H)`-relative cochains, an
`(i + 1)`-cochain `x` of `M₁` whose image in `M₂` is the differential of an `i`-cochain is a
cocycle. -/
theorem d_eq_zero_of_compAlternatingMap_eq_d_of_shortExact {i : ℕ}
    {y : equivariantRelativeCochains R M₂ Ad ρ₂ H i}
    {x : equivariantRelativeCochains R M₁ Ad ρ₁ H (i + 1)}
    (hx : (f : M₁ →ₗ[R] M₂).compAlternatingMap x.val = d R L M₂ i y.val) :
    d R L M₁ (i + 1) x.val = 0 := by
  have := hX.mono_f
  have hinj := (ModuleCat.mono_iff_injective
    ((equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).f.f (i + 2))).1 inferInstance
  have hdx : d R L M₁ (i + 1) x ∈ equivariantRelativeCochains R M₁ Ad ρ₁ H (i + 2) :=
    d_mem_equivariantRelativeCochains hρ₁ x.property
  refine congrArg Subtype.val (@hinj (⟨_, hdx⟩ : equivariantRelativeCochains R M₁ Ad ρ₁ H (i + 2))
    0 (Subtype.ext ?_))
  rw [map_zero]
  refine (coe_equivariantRelativeShortComplex_f_f_apply hf hg hfg _ _).trans ?_
  have h := cochainMap_d (f : M₁ →ₗ[R] M₂) LieHom.id f.map_lie_lieHomId (i + 1) x
  rw [coe_cochainMap_lieHomId, coe_cochainMap_lieHomId] at h
  rw [h, hx, d_d]
  exact (ZeroMemClass.coe_zero _).symm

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
          ((equivariantRelativeCochainComplex R M₃ Ad ρ₃ H hρ₃).cyclesMk z (i + 1) (by simp)
            (Subtype.ext ((coe_cochainSubcomplex_d_succ_apply _ _ i z).trans hz)))) =
      ((equivariantRelativeCochainComplex R M₁ Ad ρ₁ H hρ₁).homologyπ (i + 1)).hom
        ((equivariantRelativeCochainComplex R M₁ Ad ρ₁ H hρ₁).cyclesMk x (i + 2) (by simp)
          (Subtype.ext ((coe_cochainSubcomplex_d_succ_apply _ _ (i + 1) x).trans
            (d_eq_zero_of_compAlternatingMap_eq_d_of_shortExact hX hx)))) := by
  have hy' : ConcreteCategory.hom
      ((equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).g.f i) y = z :=
    Subtype.ext ((coe_equivariantRelativeShortComplex_g_f_apply hf hg hfg i y).trans hy)
  have hx' : ConcreteCategory.hom
      ((equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).f.f (i + 1)) x =
      ConcreteCategory.hom
        ((equivariantRelativeShortComplex H hρ₁ hρ₂ hρ₃ hf hg hfg).X₂.d i (i + 1)) y :=
    Subtype.ext ((coe_equivariantRelativeShortComplex_f_f_apply hf hg hfg (i + 1) x).trans
      (hx.trans (coe_cochainSubcomplex_d_succ_apply _ _ i y).symm))
  -- Mathlib's `ShortExact.δ_apply` is stated through `forget₂ (ModuleCat R) Ab`. On `ModuleCat`,
  -- `(forget₂ _ Ab).map φ` is `AddCommGrpCat.ofHom φ.hom` by definition (`ModuleCat.forget₂_map`),
  -- so its conclusion and side conditions agree with the forms here up to that unfolding.
  exact hX.δ_apply i (i + 1) rfl z _ y hy' x hx' (i + 2) (by simp)

end Cocycles

end TauCeti.LieModule.Cohomology
