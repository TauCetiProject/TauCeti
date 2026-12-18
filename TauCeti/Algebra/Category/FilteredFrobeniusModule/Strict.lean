/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nakayama
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.FilColimit

/-!
# Morphisms of Fontaine–Laffaille torsion modules are strict

Let `W` be a commutative ring with a surjective ring endomorphism `σ` and an element `ϖ` in the
Jacobson radical of `W` with `σ ϖ = ϖ`, for instance the Witt vectors of a perfect field of
characteristic `p` with their Frobenius and `ϖ = p`. Fontaine and Laffaille show that a morphism
`f : M ⟶ N` between generating filtered Frobenius modules, the target of finite length, is
*strict*: it maps `Fil^i M` onto `f(M) ∩ Fil^i N`. This is the key input in their proof that the
torsion category `MF_tor` is abelian (Fontaine–Laffaille, Proposition 1.8): the image of a
morphism, with the filtration induced from its target, is again a filtered Frobenius module, and a
morphism that is bijective is an isomorphism, although this fails in the category of all filtered
Frobenius modules.

## Main results

* `TauCeti.FilteredFrobeniusModule.map_fil_eq_of_surjective_filColimitMapOfLE`: **graded
  Nakayama**; with `N` Noetherian and `Fil^b N = 0` for some `b`, a linear map preserving the
  filtrations whose induced map `M~ → Ñ` is surjective maps each `Fil^i M` onto `Fil^i N`.
* `TauCeti.FilteredFrobeniusModule.map_fil_eq_range_inf_fil`: **strictness**; a morphism of
  generating filtered Frobenius modules, with target of finite length, maps `Fil^i M` onto
  `f(M) ∩ Fil^i N`.
* `TauCeti.FilteredFrobeniusModule.phi_mem_range`: the image of such a morphism is stable under
  the divided Frobenius maps of its target, on the induced filtration.
* `TauCeti.FilteredFrobeniusModule.isIso_iff_bijective`: such a morphism is an isomorphism iff it
  is bijective.

## Implementation notes

The proof runs through the module `M~` of `TauCeti.FilteredFrobeniusModule.FilColimit`, which
only depends on the filtration of `M`.

* *Graded Nakayama.* Let `g : M → N` be a linear map preserving the filtrations whose induced map
  `M~ → Ñ` is surjective, with `N` Noetherian and `Fil^b N = 0`. Reducing modulo
  `Fil^(i+1) N + ϖ Fil^i N`, the copy of `Fil^i N` in degree `i` of `Ñ` maps onto
  `Fil^i N ⧸ (Fil^(i+1) N + ϖ Fil^i N)`, while every other degree maps to zero. By descending
  induction on `i` and Nakayama's lemma, `g` maps `Fil^i M` onto `Fil^i N` for every `i`.
* *Lengths.* Let `L = f(M)` carry the filtration induced from `N`, so `L~` has the length of `L`.
  The total divided Frobenius map `φ_N : Ñ → N` is injective (Fontaine–Laffaille,
  Proposition 1.6) and carries the image of `M~` onto `f(φ_M(M~)) = L`. Hence the image of
  `M~ → L~` has length at least that of `L`, so this map is surjective, and graded Nakayama
  applies to `M → L`.

## References

* J.-M. Fontaine and G. Laffaille, *Construction de représentations p-adiques*, Ann. Sci. École
  Norm. Sup. (4) 15 (1982), §1.8, Proposition 1.8, and §§1.9–1.10.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti

namespace FilteredFrobeniusModule

variable {W : Type u} [CommRing W] {σ : W →+* W} {ϖ : W}

/-! ### Graded Nakayama -/

section GradedNakayama

variable {M N : FilteredFrobeniusModule.{v} σ ϖ}

/-- The map `Ñ → N ⧸ (Fil^(j+1) N + ϖ Fil^j N)` reducing the copy of `Fil^j N` in degree `j`
and vanishing on every other degree. -/
private def gradedReduction (N : FilteredFrobeniusModule.{v} σ ϖ) (j : ℤ) :
    N.FilColimit →ₗ[W] N ⧸ (N.fil (j + 1) ⊔ Ideal.span {ϖ} • N.fil j) :=
  N.filColimitLift
    (fun k => if k = j then (N.fil (j + 1) ⊔ Ideal.span {ϖ} • N.fil j).mkQ ∘ₗ (N.fil k).subtype
      else 0)
    fun k x hx => by
      split_ifs with h₁ h₂ h₂
      · omega
      · subst h₁
        simpa [Submodule.Quotient.mk_eq_zero] using Submodule.mem_sup_left hx
      · subst h₂
        rw [LinearMap.zero_apply, eq_comm]
        exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right
          (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) hx))
      · rfl

private theorem gradedReduction_filColimitMk (N : FilteredFrobeniusModule.{v} σ ϖ) (j : ℤ)
    (x : N.fil j) : gradedReduction N j (N.filColimitMk j x) = Submodule.Quotient.mk (x : N) := by
  simp [gradedReduction]

/-- After reduction modulo `Fil^(j+1) N + ϖ Fil^j N`, the image of `M~ → Ñ` is the image of
`g (Fil^j M)`. -/
private theorem gradedReduction_filColimitMapOfLE_mem {g : M →ₗ[W] N}
    (hg : ∀ i, M.fil i ≤ (N.fil i).comap g) (j : ℤ) (z : M.FilColimit) :
    gradedReduction N j (filColimitMapOfLE g hg z) ∈
      ((M.fil j).map g).map (N.fil (j + 1) ⊔ Ideal.span {ϖ} • N.fil j).mkQ := by
  suffices h : LinearMap.range (gradedReduction N j ∘ₗ filColimitMapOfLE g hg) ≤
      ((M.fil j).map g).map (N.fil (j + 1) ⊔ Ideal.span {ϖ} • N.fil j).mkQ from
    h ⟨z, rfl⟩
  rw [LinearMap.range_eq_map, ← iSup_range_filColimitMk, Submodule.map_iSup, iSup_le_iff]
  rintro k _ ⟨_, ⟨x, rfl⟩, rfl⟩
  by_cases hk : k = j
  · subst hk
    simp only [LinearMap.comp_apply, filColimitMapOfLE_filColimitMk,
      gradedReduction_filColimitMk]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem x.property)
  · simp [gradedReduction, hk]

private theorem map_fil_eq_of_fil_eq_bot {g : M →ₗ[W] N} (hg : ∀ i, M.fil i ≤ (N.fil i).comap g)
    {i : ℤ} (hi : N.fil i = ⊥) : (M.fil i).map g = N.fil i :=
  (eq_bot_iff.2 ((Submodule.map_le_iff_le_comap.2 (hg i)).trans hi.le)).trans hi.symm

/-- The inductive step of graded Nakayama: if `g` maps `Fil^(j+1) M` onto `Fil^(j+1) N`, then it
maps `Fil^j M` onto `Fil^j N`. -/
private theorem map_fil_eq_of_succ (hϖ : ϖ ∈ Ring.jacobson W) [IsNoetherian W N]
    {g : M →ₗ[W] N} (hg : ∀ i, M.fil i ≤ (N.fil i).comap g)
    (hsurj : Function.Surjective (filColimitMapOfLE g hg)) {j : ℤ}
    (hj : (M.fil (j + 1)).map g = N.fil (j + 1)) : (M.fil j).map g = N.fil j := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (hg j))
    (Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      ((Ideal.span_singleton_le_iff_mem _).2 hϖ) fun y hy => ?_)
  obtain ⟨z, hz⟩ := hsurj (N.filColimitMk j ⟨y, hy⟩)
  have hmem := gradedReduction_filColimitMapOfLE_mem hg j z
  rw [hz, gradedReduction_filColimitMk] at hmem
  have hy' : y ∈ (N.fil (j + 1) ⊔ Ideal.span {ϖ} • N.fil j) ⊔ (M.fil j).map g := by
    rw [← Submodule.comap_map_mkQ, Submodule.mem_comap]
    exact hmem
  have hle : N.fil (j + 1) ≤ (M.fil j).map g :=
    hj ▸ Submodule.map_mono (M.fil_antitone (lt_add_one j).le)
  exact sup_le (sup_le (hle.trans le_sup_left) le_sup_right) le_sup_left hy'

/-- **Graded Nakayama for filtered modules.** Let `ϖ` lie in the Jacobson radical of `W`, let `N`
be Noetherian with `Fil^b N = 0`, and let `g : M → N` be a linear map preserving the filtrations
whose induced map `M~ → Ñ` is surjective. Then `g` maps `Fil^i M` onto `Fil^i N` for every `i`. -/
theorem map_fil_eq_of_surjective_filColimitMapOfLE (hϖ : ϖ ∈ Ring.jacobson W) [IsNoetherian W N]
    {b : ℤ} (hb : N.fil b = ⊥) {g : M →ₗ[W] N} (hg : ∀ i, M.fil i ≤ (N.fil i).comap g)
    (hsurj : Function.Surjective (filColimitMapOfLE g hg)) (i : ℤ) :
    (M.fil i).map g = N.fil i := by
  rcases le_or_gt b i with hbi | hib
  · exact map_fil_eq_of_fil_eq_bot hg (le_bot_iff.1 (hb ▸ N.fil_antitone hbi))
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = b - n := ⟨(b - i).toNat, by omega⟩
  clear hib
  induction n with
  | zero => simpa using map_fil_eq_of_fil_eq_bot hg hb
  | succ n ih =>
    refine map_fil_eq_of_succ hϖ hg hsurj ?_
    rwa [show b - ((n + 1 : ℕ) : ℤ) + 1 = b - n by push_cast; ring]

end GradedNakayama

/-! ### Strictness of morphisms -/

section Strict

variable {M N : FilteredFrobeniusModule.{v} σ ϖ}

/-- A submodule `L` of `N` with the filtration `L ∩ Fil^i N` induced from `N`. Its module `L~`
only depends on this filtration; its divided Frobenius maps are taken to be zero, since `L` need
not be stable under those of `N`.

Its carrier is definitionally `L` and its `i`-th filtration is definitionally
`(N.fil i).comap L.subtype`. The helpers `toImage`, `ofInduced`, `fil_le_comap_toImage` and
`fil_le_comap_ofInduced`, and the `IsNoetherian` instance in `map_fil_eq_range_inf_fil`, rely on
these definitional equalities. -/
private def inducedFiltration (N : FilteredFrobeniusModule.{v} σ ϖ) (L : Submodule W N) :
    FilteredFrobeniusModule.{v} σ ϖ where
  toModuleCat := ModuleCat.of W L
  fil i := (N.fil i).comap L.subtype
  fil_antitone _ _ h := Submodule.comap_mono (N.fil_antitone h)
  iSup_fil := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : (x : N) ∈ ⨆ i, N.fil i := N.iSup_fil ▸ Submodule.mem_top
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ N.fil_antitone.directed_le).1 hx
    exact Submodule.mem_iSup_of_mem i hi
  iInf_fil := by
    rw [← Submodule.comap_iInf, N.iInf_fil, Submodule.comap_bot, Submodule.ker_subtype]
  phi _ := 0
  phi_succ _ _ _ := by simp

private theorem isSupportedIn_inducedFiltration {a b : ℤ} (hab : N.IsSupportedIn a b)
    (L : Submodule W N) : (inducedFiltration N L).IsSupportedIn a b := by
  refine (isSupportedIn_iff _ _ _).2 ⟨?_, ?_⟩
  · simp only [inducedFiltration, hab.fil_eq_top le_rfl]
    exact Submodule.comap_top L.subtype
  · simp only [inducedFiltration, hab.fil_eq_bot (lt_add_one b)]
    exact (Submodule.comap_bot L.subtype).trans L.ker_subtype

/-- The corestriction `M → f(M)` of a morphism `f`, with the filtration on `f(M)` induced from
`N`. -/
private def toImage (f : M ⟶ N) : M →ₗ[W] inducedFiltration N (LinearMap.range f.hom) :=
  f.hom.rangeRestrict

private theorem fil_le_comap_toImage (f : M ⟶ N) (i : ℤ) :
    M.fil i ≤ ((inducedFiltration N (LinearMap.range f.hom)).fil i).comap (toImage f) :=
  fun _ hx => f.map_fil i hx

/-- The inclusion of a submodule `L` of `N`, with its induced filtration, into `N`. -/
private def ofInduced (L : Submodule W N) : inducedFiltration N L →ₗ[W] N :=
  L.subtype

private theorem fil_le_comap_ofInduced (L : Submodule W N) (i : ℤ) :
    (inducedFiltration N L).fil i ≤ (N.fil i).comap (ofInduced L) :=
  fun _ hx => hx

private theorem ofInduced_comp_toImage (f : M ⟶ N) :
    ofInduced (LinearMap.range f.hom) ∘ₗ toImage f = f.hom :=
  f.hom.subtype_comp_rangeRestrict

private theorem filColimitMap_eq_comp (f : M ⟶ N) :
    filColimitMap f = filColimitMapOfLE _ (fil_le_comap_ofInduced (LinearMap.range f.hom)) ∘ₗ
      filColimitMapOfLE _ (fil_le_comap_toImage f) := by
  ext
  simp only [LinearMap.comp_apply, filColimitMap_filColimitMk, filColimitMapOfLE_filColimitMk]
  exact filColimitMk_congr rfl (LinearMap.congr_fun (ofInduced_comp_toImage f) _).symm _ _

/-- The heart of strictness: for a morphism `f` of generating modules with target of finite length,
the map `M~ → f(M)~`, for the filtration of `f(M)` induced from `N`, is surjective. Its image has
the length of `f(M)`, because `φ_N` maps the image of `M~` in `Ñ` injectively onto `f(M)`. -/
private theorem surjective_filColimitMapOfLE_toImage [RingHomSurjective σ] (hσϖ : σ ϖ = ϖ)
    [IsArtinian W N] [IsNoetherian W N] (hM : M.IsGenerating) (hN : N.IsGenerating)
    (f : M ⟶ N) : Function.Surjective (filColimitMapOfLE _ (fil_le_comap_toImage f)) := by
  set L := LinearMap.range f.hom
  set H := LinearMap.range (filColimitMapOfLE _ (fil_le_comap_toImage f))
  obtain ⟨a, b, hab⟩ := N.exists_isSupportedIn
  have hBL : Module.length W (inducedFiltration N L).FilColimit = Module.length W L :=
    length_filColimit (isSupportedIn_inducedFiltration hab L)
  -- `φ_N` is injective and carries the image `R` of `M~` in `Ñ` onto `L`.
  have hφN := (isGenerating_iff_injective_totalPhi hσϖ).1 hN
  have hRL : (LinearMap.range (filColimitMap f)).map (N.totalPhi hσϖ) = L := by
    have hcomp : N.totalPhi hσϖ ∘ₛₗ filColimitMap f = f.hom ∘ₛₗ M.totalPhi hσϖ :=
      LinearMap.ext (totalPhi_filColimitMap hσϖ f)
    rw [LinearMap.range_eq_map, ← Submodule.map_comp, hcomp, Submodule.map_comp,
      ← LinearMap.range_eq_map, LinearMap.range_eq_top.2
        ((isGenerating_iff_surjective_totalPhi hσϖ).1 hM), Submodule.map_top]
  -- So `R` has the length of `L`; as `R` is the image of `H`, `H` has length at least that of `L`.
  have hlenR : Module.length W (LinearMap.range (filColimitMap f)) = Module.length W L := by
    rw [← hRL]
    exact ((N.totalPhi hσϖ).submoduleMap _).length_eq_of_bijective
      ⟨fun x y hxy => Subtype.ext (hφN (congrArg Subtype.val hxy)),
        (N.totalPhi hσϖ).submoduleMap_surjective _⟩
  have hRH : Module.length W (LinearMap.range (filColimitMap f)) ≤ Module.length W H := by
    rw [filColimitMap_eq_comp, LinearMap.range_comp]
    exact Module.length_le_of_surjective _ (LinearMap.submoduleMap_surjective _ H)
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_of_le_of_length_eq le_top ?_ (le_antisymm (Submodule.length_mono le_top) ?_)
  · refine ne_top_of_le_ne_top ?_ (Submodule.length_mono le_top)
    rw [Module.length_top, hBL]
    exact Module.length_ne_top
  · rw [Module.length_top, hBL, ← hlenR]
    exact hRH

/-- **Fontaine–Laffaille: morphisms of `MF_tor` are strict.** Let `σ` be surjective with
`σ ϖ = ϖ`, and `ϖ` in the Jacobson radical of `W`. A morphism `f : M ⟶ N` of generating filtered
Frobenius modules, with `N` of finite length, maps `Fil^i M` onto `f(M) ∩ Fil^i N`. -/
theorem map_fil_eq_range_inf_fil [RingHomSurjective σ] (hσϖ : σ ϖ = ϖ)
    (hϖ : ϖ ∈ Ring.jacobson W) [IsArtinian W N] [IsNoetherian W N] (hM : M.IsGenerating)
    (hN : N.IsGenerating) (f : M ⟶ N) (i : ℤ) :
    (M.fil i).map f.hom = LinearMap.range f.hom ⊓ N.fil i := by
  obtain ⟨a, b, hab⟩ := N.exists_isSupportedIn
  have : IsNoetherian W (inducedFiltration N (LinearMap.range f.hom)) :=
    inferInstanceAs (IsNoetherian W (LinearMap.range f.hom))
  -- Graded Nakayama for `M → f(M)` identifies the image filtration with the induced one.
  have hmap := map_fil_eq_of_surjective_filColimitMapOfLE hϖ
    ((isSupportedIn_inducedFiltration hab _).fil_eq_bot (lt_add_one b)) _
    (surjective_filColimitMapOfLE_toImage hσϖ hM hN f) i
  rw [← ofInduced_comp_toImage f, Submodule.map_comp, hmap]
  exact Submodule.map_comap_subtype _ (N.fil i)

/-- The image of a morphism `f` as in `map_fil_eq_range_inf_fil` is stable under the divided
Frobenius maps of `N` on the induced filtration: `φ^i (f(M) ∩ Fil^i N) ⊆ f(M)`. -/
theorem phi_mem_range [RingHomSurjective σ] (hσϖ : σ ϖ = ϖ) (hϖ : ϖ ∈ Ring.jacobson W)
    [IsArtinian W N] [IsNoetherian W N] (hM : M.IsGenerating) (hN : N.IsGenerating) (f : M ⟶ N)
    {i : ℤ} {y : N} (hy : y ∈ LinearMap.range f.hom) (hyi : y ∈ N.fil i) :
    N.phi i ⟨y, hyi⟩ ∈ LinearMap.range f.hom := by
  have hmem : y ∈ (M.fil i).map f.hom := by
    rw [map_fil_eq_range_inf_fil hσϖ hϖ hM hN f i]
    exact ⟨hy, hyi⟩
  obtain ⟨x, hx, rfl⟩ := hmem
  exact ⟨_, f.hom_phi i x hx⟩

/-- A morphism of generating filtered Frobenius modules, with target of finite length, is an
isomorphism iff its underlying linear map is bijective. In the category of all filtered Frobenius
modules a bijective morphism need not be an isomorphism. -/
theorem isIso_iff_bijective [RingHomSurjective σ] (hσϖ : σ ϖ = ϖ) (hϖ : ϖ ∈ Ring.jacobson W)
    [IsArtinian W N] [IsNoetherian W N] (hM : M.IsGenerating) (hN : N.IsGenerating)
    (f : M ⟶ N) : IsIso f ↔ Function.Bijective f.hom := by
  rw [isIso_iff_bijective_and_map_fil_eq, and_iff_left_iff_imp]
  intro hf i
  rw [map_fil_eq_range_inf_fil hσϖ hϖ hM hN f i, LinearMap.range_eq_top.2 hf.2, top_inf_eq]

end Strict

end FilteredFrobeniusModule

end TauCeti
