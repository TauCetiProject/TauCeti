/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Hom
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
public import TauCeti.RingTheory.Length
import TauCeti.Algebra.Module.LinearMap.HomLength

/-!
# Injective cogenerators over a commutative ring

Let `R` be a commutative ring and `E` an injective `R`-module, with dual `D(M) = Hom_R(M, E)`.
This file isolates what `E` must satisfy for `D` to behave like Matlis duality. If `E` receives a
nonzero map from `R ⧸ 𝔪` for every maximal ideal `𝔪`, then `E` is a cogenerator. If moreover each
`Hom_R(R ⧸ 𝔪, E)` has length one, then `D` preserves length, by induction on a composition series
and exactness of `Hom_R(-, E)`, and the evaluation map `M → D(D(M))` is bijective for every module
of finite length, an injective map between modules of the same finite length being bijective.

## Main results

* `TauCeti.injective_applyₗ_of_forall_isMaximal`: an injective module receiving a nonzero map from
  every `R ⧸ 𝔪` is a cogenerator.
* `TauCeti.length_linearMap_of_isSimpleModule`: if each `Hom_R(R ⧸ 𝔪, E)` has length one, then so
  does `Hom_R(S, E)` for every simple module `S`; injectivity of `E` is not needed.
* `TauCeti.length_linearMap_of_forall_isMaximal` and `TauCeti.bijective_applyₗ_of_forall_isMaximal`:
  if moreover `E` is injective, then `D` preserves length and biduality holds for modules of finite
  length.
* `TauCeti.exists_apply_ne_zero_of_forall_isMaximal` and `TauCeti.exists_apply_ne_zero_of_notMem`:
  under the cogenerator hypothesis, `E` separates points, and points from submodules.
* `TauCeti.bijective_of_bijective_comp_comp`: under the same hypothesis, a semilinear map `g` is
  bijective if `ℓ ↦ e ∘ ℓ ∘ g` is a bijection of the duals, for a semilinear `e : E → E`; the two
  halves are `TauCeti.injective_of_surjective_comp_comp` and
  `TauCeti.surjective_of_injective_comp_comp`.
* `TauCeti.bijective_of_bijective_comp_comp_of_bijective_applyₗ`: for an arbitrary module `E` over a
  commutative semiring, the same criterion for `g : M → N` when evaluation into the double `E`-dual
  is bijective for `M` and injective for `N`.
* `TauCeti.injective_flip_of_surjective`: a surjective pairing into `E` is non-degenerate in the
  other variable.
* `TauCeti.bijective_of_injective_of_injective_flip`: a pairing into `E` that is non-degenerate in
  both variables, one of which has finite length, identifies each side with the dual of the other.
* `TauCeti.dualAnnihilatorOrderEmbedding`,
  `TauCeti.isArtinian_of_isNoetherian_linearMap_of_forall_isMaximal`, and
  `TauCeti.isNoetherian_of_isArtinian_linearMap_of_forall_isMaximal`: annihilation embeds the
  submodule lattice into the opposite submodule lattice of the dual over any commuting scalar
  semiring, so chain conditions transfer contravariantly.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Section II.3,
  Theorem 3.3.
* The Stacks Project, Section 47.7, Matlis duality, Tag 08Z1.
-/

public section

noncomputable section

namespace TauCeti

open LinearMap

universe u v w

section CompComp

variable {R : Type*} [CommSemiring R] {E M N : Type*} [AddCommMonoid E] [Module R E]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {σ τ : R →+* R}
  [RingHomCompTriple σ τ (.id R)] {g : M →ₛₗ[σ] N} {e : E →ₛₗ[τ] E}

/-- Let `g : M → N` be `σ`-semilinear and `e : E → E` be `τ`-semilinear, for ring endomorphisms of
`R` with `τ ∘ σ = 1`. If the linear maps `M → E` separate the points of `M` and `ℓ ↦ e ∘ ℓ ∘ g` is a
surjection `Hom_R(N, E) → Hom_R(M, E)`, then `g` is injective. -/
theorem injective_of_surjective_comp_comp
    (hM : Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E))
    (h : Function.Surjective fun ℓ : N →ₗ[R] E ↦ ((e ∘ₛₗ ℓ) ∘ₛₗ g : M →ₗ[R] E)) :
    Function.Injective g := by
  refine fun x y hxy ↦ hM (LinearMap.ext fun ψ ↦ ?_)
  obtain ⟨ℓ, rfl⟩ := h ψ
  simp [hxy]

/-- If `ℓ ↦ e ∘ ℓ ∘ g` is injective on `Hom_R(N, E)` and the linear maps `N → E` separate the points
of `N`, then `σ ∘ τ` acts on `N` as the identity, although only `τ ∘ σ = 1` is assumed. -/
private theorem smul_eq_smul_of_injective_comp_comp
    (hN : Function.Injective (LinearMap.applyₗ : N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E))
    (h : Function.Injective fun ℓ : N →ₗ[R] E ↦ ((e ∘ₛₗ ℓ) ∘ₛₗ g : M →ₗ[R] E)) (r : R) (y : N) :
    σ (τ r) • y = r • y := by
  refine hN (LinearMap.ext fun ℓ ↦ ?_)
  have h0 : σ (τ r) • ℓ = r • ℓ := h <| LinearMap.ext fun x ↦ by
    simp [map_smulₛₗ e, RingHomCompTriple.comp_apply (σ₁₂ := σ) (σ₂₃ := τ)]
  simpa using LinearMap.congr_fun h0 y

/-- **Biduality detects bijectivity of semilinear maps.** Let `σ` and `τ` be ring endomorphisms of
`R` with `τ ∘ σ = 1`, for instance inverse automorphisms, let `g : M → N` be `σ`-semilinear and let
`e : E → E` be `τ`-semilinear. If evaluation into the double `E`-dual is bijective for `M` and
injective for `N`, and `ℓ ↦ e ∘ ℓ ∘ g` is a bijection `Hom_R(N, E) → Hom_R(M, E)`, then `g` is
bijective. -/
theorem bijective_of_bijective_comp_comp_of_bijective_applyₗ
    (hM : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E))
    (hN : Function.Injective (LinearMap.applyₗ : N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E))
    (h : Function.Bijective fun ℓ : N →ₗ[R] E ↦ ((e ∘ₛₗ ℓ) ∘ₛₗ g : M →ₗ[R] E)) :
    Function.Bijective g := by
  have hστ (r : R) : τ (σ r) = r := RingHomCompTriple.comp_apply (σ₁₃ := .id R)
  choose S hS using h.2
  have hS' (ψ : M →ₗ[R] E) (x : M) : e (S ψ (g x)) = ψ x := LinearMap.congr_fun (hS ψ) x
  -- By biduality for `M`, the linear form `e ∘ ℓ ∘ g ↦ e (ℓ y)` on `Hom(M, E)` is evaluation at some
  -- `β y`. The resulting map `β : N → M` is the inverse of `g`.
  have hβ (y : N) : ∃ x : M, ∀ ℓ : N →ₗ[R] E, e (ℓ (g x)) = e (ℓ y) := by
    have hadd (ψ ψ' : M →ₗ[R] E) : S (ψ + ψ') = S ψ + S ψ' :=
      h.1 (LinearMap.ext fun x ↦ by simp [hS'])
    have hsmul (r : R) (ψ : M →ₗ[R] E) : S (r • ψ) = σ r • S ψ :=
      h.1 (LinearMap.ext fun x ↦ by simp [hS', map_smulₛₗ e, hστ])
    obtain ⟨x, hx⟩ := hM.2
      { toFun ψ := e (S ψ y)
        map_add' ψ ψ' := by simp [hadd]
        map_smul' r ψ := by simp [hsmul, map_smulₛₗ e, hστ] }
    refine ⟨x, fun ℓ ↦ ?_⟩
    have hℓ : S ((e ∘ₛₗ ℓ) ∘ₛₗ g) = ℓ := h.1 (hS _)
    simpa [hℓ] using LinearMap.congr_fun hx ((e ∘ₛₗ ℓ) ∘ₛₗ g)
  choose β hβ using hβ
  refine ⟨injective_of_surjective_comp_comp hM.1 h.2, fun y ↦ ⟨β y, hN (LinearMap.ext fun ℓ ↦ ?_)⟩⟩
  -- `ℓ ∘ g ∘ β` is linear and agrees with `ℓ` on the range of `g`, so it is `ℓ`.
  have hβ_eq {z : N} {x : M} (H : ∀ ℓ : N →ₗ[R] E, e (ℓ z) = e (ℓ (g x))) : β z = x :=
    hM.1 (LinearMap.ext fun ψ ↦ by simpa [hS'] using (hβ z (S ψ)).trans (H (S ψ)))
  let ℓ' : N →ₗ[R] E :=
    { toFun z := ℓ (g (β z))
      map_add' z z' := by
        rw [hβ_eq (z := z + z') (x := β z + β z') fun ℓ ↦ by simp [hβ]]
        simp
      map_smul' r z := by
        rw [hβ_eq (z := r • z) (x := τ r • β z) fun ℓ ↦ by
          simp [hβ, map_smulₛₗ e, map_smulₛₗ g, hστ]]
        simp [map_smulₛₗ g, smul_eq_smul_of_injective_comp_comp hN h.1] }
  exact LinearMap.congr_fun (h.1 (LinearMap.ext fun x ↦ by simp [ℓ', hβ_eq fun _ ↦ rfl]) : ℓ' = ℓ) y

end CompComp

section Cogenerator

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]
  [Module.Injective R E] [Small.{v} R]

/-- **A cogenerator test.** An injective module `E` that receives a nonzero map from `R ⧸ 𝔪` for
every maximal ideal `𝔪` is a cogenerator: the evaluation map `M → Hom_R(Hom_R(M, E), E)` is
injective for every module `M`. -/
theorem injective_applyₗ_of_forall_isMaximal
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {M : Type w} [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm => ?_
  by_contra hm0
  -- The annihilator of `m` is proper, so it lies in a maximal ideal `𝔪`.
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker (LinearMap.toSpanSingleton R M m))
    ((Ideal.ne_top_iff_one _).mpr fun h => hm0 (by simpa using h))
  -- A nonzero element `x` of `E` killed by `𝔪` is the image of `m` under some map `M → E`.
  have := hE 𝔪 h𝔪
  obtain ⟨φ, hφ⟩ := exists_ne (0 : R ⧸ 𝔪 →ₗ[R] E)
  let x := 𝔪.quotientLinearMapEquivTorsionBySet E φ
  have hx : (x : E) ≠ 0 := fun h => hφ <|
    (𝔪.quotientLinearMapEquivTorsionBySet E).map_eq_zero_iff.mp (Subtype.ext h)
  obtain ⟨g, hg⟩ := (exists_linearMap_apply_eq_iff_forall_smul_eq_zero (a := m)
    (x := (x : E))).mpr fun r hr =>
      (Submodule.mem_torsionBySet_iff _ _).mp x.prop ⟨r, hle (by simpa using hr)⟩
  exact hx (hg ▸ LinearMap.congr_fun hm g)

/-- **`E` separates points.** If `E` is injective and receives a nonzero map from `R ⧸ 𝔪` for every
maximal ideal `𝔪`, then every nonzero element of a module is detected by a linear map to `E`. -/
theorem exists_apply_ne_zero_of_forall_isMaximal
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {M : Type w} [AddCommGroup M] [Module R M] {m : M} (hm : m ≠ 0) :
    ∃ ψ : M →ₗ[R] E, ψ m ≠ 0 := by
  by_contra! h
  refine hm (injective_applyₗ_of_forall_isMaximal hE ?_)
  ext ψ
  simp [h ψ]

/-- **`E` separates points from submodules.** Under the hypotheses of
`TauCeti.exists_apply_ne_zero_of_forall_isMaximal`, an element outside a submodule `N` is detected
by a linear map to `E` that vanishes on `N`. -/
theorem exists_apply_ne_zero_of_notMem
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {M : Type w} [AddCommGroup M] [Module R M] {N : Submodule R M} {m : M} (hm : m ∉ N) :
    ∃ ψ : M →ₗ[R] E, ψ m ≠ 0 ∧ ∀ x ∈ N, ψ x = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_apply_ne_zero_of_forall_isMaximal hE
    (m := N.mkQ m) (by rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero])
  exact ⟨ψ ∘ₗ N.mkQ, hψ, fun x hx ↦ by
    simp [(Submodule.Quotient.mk_eq_zero N).mpr hx]⟩

/-- Let `g : M → N` be `σ`-semilinear and `e : E → E` be `τ`-semilinear, for ring endomorphisms of
`R` with `τ ∘ σ = 1`. Under the hypotheses of `TauCeti.exists_apply_ne_zero_of_forall_isMaximal`,
if `ℓ ↦ e ∘ ℓ ∘ g` is an injection `Hom_R(N, E) → Hom_R(M, E)`, then `g` is surjective. -/
theorem surjective_of_injective_comp_comp
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E)) {σ τ : R →+* R}
    [RingHomCompTriple σ τ (.id R)] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {g : M →ₛₗ[σ] N} {e : E →ₛₗ[τ] E}
    (h : Function.Injective fun ℓ : N →ₗ[R] E ↦ ((e ∘ₛₗ ℓ) ∘ₛₗ g : M →ₗ[R] E)) :
    Function.Surjective g := by
  -- `σ ∘ τ` acts as the identity on `N`, so the range of `g` is a submodule although `σ` need not
  -- be surjective.
  have hr := smul_eq_smul_of_injective_comp_comp (injective_applyₗ_of_forall_isMaximal hE) h
  let P : Submodule R N :=
    { AddMonoidHom.range g.toAddMonoidHom with
      smul_mem' := by
        rintro r _ ⟨x, rfl⟩
        exact ⟨τ r • x, by simp [map_smulₛₗ g, hr]⟩ }
  intro y
  by_contra hy
  obtain ⟨ψ, hψy, hψ⟩ := exists_apply_ne_zero_of_notMem hE (N := P) (m := y) hy
  refine hψy (LinearMap.congr_fun (h (a₁ := ψ) (a₂ := 0) (LinearMap.ext fun x ↦ ?_)) y)
  simp [hψ (g x) ⟨x, rfl⟩]

/-- **An injective cogenerator detects bijectivity of semilinear maps.** Let `σ` and `τ` be ring
endomorphisms of `R` with `τ ∘ σ = 1`, for instance inverse automorphisms, let `g : M → N` be
`σ`-semilinear and let `e : E → E` be `τ`-semilinear. Under the hypotheses of
`TauCeti.exists_apply_ne_zero_of_forall_isMaximal`, if `ℓ ↦ e ∘ ℓ ∘ g` is a bijection
`Hom_R(N, E) → Hom_R(M, E)`, then `g` is bijective. For `σ = 1` and `e = 1` this says that
`Hom_R(-, E)` reflects isomorphisms. -/
theorem bijective_of_bijective_comp_comp
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E)) {σ τ : R →+* R}
    [RingHomCompTriple σ τ (.id R)] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {g : M →ₛₗ[σ] N} {e : E →ₛₗ[τ] E}
    (h : Function.Bijective fun ℓ : N →ₗ[R] E ↦ ((e ∘ₛₗ ℓ) ∘ₛₗ g : M →ₗ[R] E)) :
    Function.Bijective g :=
  ⟨injective_of_surjective_comp_comp (injective_applyₗ_of_forall_isMaximal hE) h.2,
    surjective_of_injective_comp_comp hE h.1⟩

/-- **A surjective pairing is non-degenerate in the other variable.** Under the hypotheses of
`TauCeti.exists_apply_ne_zero_of_forall_isMaximal`, if every linear form on `N` is of the form
`f m`, then `f.flip : N → Hom_R(M, E)` is injective. -/
theorem injective_flip_of_surjective
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E)) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N →ₗ[R] E}
    (hf : Function.Surjective f) : Function.Injective f.flip := by
  refine (injective_iff_map_eq_zero _).mpr fun n hn ↦ ?_
  by_contra hne
  obtain ⟨ψ, hψ⟩ := exists_apply_ne_zero_of_forall_isMaximal hE hne
  obtain ⟨m, rfl⟩ := hf ψ
  exact hψ (by rw [← LinearMap.flip_apply, hn, LinearMap.zero_apply])

section Annihilator

variable (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
  (S : Type*) [Semiring S] [Module S E] [SMulCommClass R S E]
include hE

/-- Restriction kernels in the `E`-dual reverse and reflect inclusion of submodules when `E`
is an injective cogenerator. -/
theorem ker_lcomp_subtype_le_iff_ge_of_forall_isMaximal
    {M : Type w} [AddCommGroup M] [Module R M] (N P : Submodule R M) :
    ker (N.subtype.lcomp S E) ≤ ker (P.subtype.lcomp S E) ↔ P ≤ N := by
  constructor
  · intro h x hx
    by_contra hxN
    obtain ⟨ψ, hψx, hψN⟩ := exists_apply_ne_zero_of_notMem hE hxN
    have hψker : ψ ∈ ker (N.subtype.lcomp S E) := LinearMap.mem_ker.mpr <|
      LinearMap.ext fun y ↦ hψN y y.property
    exact hψx (LinearMap.congr_fun (h hψker) ⟨x, hx⟩)
  · intro h f hf
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hf ⟨x, h x.property⟩

/-- Dual annihilation embeds the submodule lattice into the opposite lattice of submodules of the
`E`-dual. The dual scalars act on the target `E` and need only commute with `R`. -/
def dualAnnihilatorOrderEmbedding {M : Type w} [AddCommGroup M] [Module R M] :
    Submodule R M ↪o (Submodule S (M →ₗ[R] E))ᵒᵈ :=
  OrderEmbedding.ofMapLEIff (fun N ↦ OrderDual.toDual (ker (N.subtype.lcomp S E)))
    (fun _ _ ↦ ker_lcomp_subtype_le_iff_ge_of_forall_isMaximal hE S _ _)

/-- The dual annihilator embedding assigns to `N` the maps vanishing on `N`. -/
@[simp]
theorem dualAnnihilatorOrderEmbedding_apply {M : Type w} [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    dualAnnihilatorOrderEmbedding hE S N =
      OrderDual.toDual (ker (N.subtype.lcomp S E)) :=
  (rfl)

/-- A module is Artinian if its dual into an injective cogenerator is Noetherian, even for a
commuting scalar action on the dual. -/
theorem isArtinian_of_isNoetherian_linearMap_of_forall_isMaximal
    {M : Type w} [AddCommGroup M] [Module R M] [IsNoetherian S (M →ₗ[R] E)] :
    IsArtinian R M :=
  (dualAnnihilatorOrderEmbedding (M := M) hE S).wellFoundedLT

/-- A module is Noetherian if its dual into an injective cogenerator is Artinian, even for a
commuting scalar action on the dual. -/
theorem isNoetherian_of_isArtinian_linearMap_of_forall_isMaximal
    {M : Type w} [AddCommGroup M] [Module R M] [IsArtinian S (M →ₗ[R] E)] :
    IsNoetherian R M := by
  rw [isNoetherian_iff]
  exact (dualAnnihilatorOrderEmbedding (M := M) hE S).dual.wellFounded ‹_›

end Annihilator

variable (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)
include hE

omit [Module.Injective R E] [Small.{v} R] in
/-- If `Hom_R(R ⧸ 𝔪, E)` has length one for every maximal ideal `𝔪`, then `Hom_R(S, E)` has
length one for every simple module `S`. -/
theorem length_linearMap_of_isSimpleModule {S : Type w} [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] : Module.length R (S →ₗ[R] E) = 1 := by
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R S›
  rw [(e.arrowCongr (LinearEquiv.refl R E)).length_eq]
  exact hE 𝔪 h𝔪

omit [Module.Injective R E] [Small.{v} R] in
/-- If `Hom_R(R ⧸ 𝔪, E)` has length one, it is nontrivial: the cogenerator hypothesis of
`TauCeti.injective_applyₗ_of_forall_isMaximal`. -/
theorem nontrivial_linearMap_of_isMaximal (𝔪 : Ideal R) (h𝔪 : 𝔪.IsMaximal) :
    Nontrivial (R ⧸ 𝔪 →ₗ[R] E) :=
  Module.length_pos_iff.mp (by rw [hE 𝔪 h𝔪]; exact zero_lt_one)

/-- The dual of a module of finite length has the same length. -/
private theorem length_linearMap_of_isFiniteLength {M : Type w} [AddCommGroup M] [Module R M]
    (hM : IsFiniteLength R M) : Module.length R (M →ₗ[R] E) = Module.length R M := by
  induction hM with
  | of_subsingleton => simp [Module.length_eq_zero]
  | @of_simple_quotient M _ _ N _ _ ih =>
    -- Dualize `0 → N → M → M ⧸ N → 0` to the short exact `0 → D(M ⧸ N) → D(M) → D(N) → 0`.
    rw [Module.length_eq_add_of_exact _ _ N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N),
      length_linearMap_eq_add_of_extension R E N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
        (Module.Injective.extension_property R E N M N.subtype N.injective_subtype),
      ih, length_linearMap_of_isSimpleModule hE (S := M ⧸ N), Module.length_eq_one R (M ⧸ N),
      add_comm]

/-- **The dual preserves length.** If `E` is injective and `Hom_R(R ⧸ 𝔪, E)` has length one for
every maximal ideal `𝔪`, then `Hom_R(M, E)` has the same length as `M`, for every module `M`. In
particular `M` has finite length exactly when its dual does. -/
theorem length_linearMap_of_forall_isMaximal (M : Type w) [AddCommGroup M] [Module R M] :
    Module.length R (M →ₗ[R] E) = Module.length R M := by
  by_cases hM : IsFiniteLength R M
  · exact length_linearMap_of_isFiniteLength hE hM
  -- If `D(M)` had finite length, `M` would embed in the module `D(D(M))` of finite length.
  have hD : ¬ IsFiniteLength R (M →ₗ[R] E) := fun hD => hM <| by
    refine IsFiniteLength.of_injective ?_
      (injective_applyₗ_of_forall_isMaximal (nontrivial_linearMap_of_isMaximal hE))
    rw [← Module.length_ne_top_iff, length_linearMap_of_isFiniteLength hE hD]
    exact Module.length_ne_top_iff.mpr hD
  rw [← Module.length_ne_top_iff, not_not] at hM hD
  rw [hM, hD]

/-- **Biduality for modules of finite length.** If `E` is injective and `Hom_R(R ⧸ 𝔪, E)` has
length one for every maximal ideal `𝔪`, then the evaluation map `M → Hom_R(Hom_R(M, E), E)` is
bijective for every module `M` of finite length. -/
theorem bijective_applyₗ_of_forall_isMaximal {M : Type w} [AddCommGroup M] [Module R M]
    (hM : IsFiniteLength R M) :
    Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) := by
  have hinj := injective_applyₗ_of_forall_isMaximal (nontrivial_linearMap_of_isMaximal hE)
    (M := M)
  refine ⟨hinj, surjective_of_injective_of_length_eq hinj (Module.length_ne_top_iff.mpr hM) ?_⟩
  rw [length_linearMap_of_forall_isMaximal hE, length_linearMap_of_forall_isMaximal hE]

/-- **A pairing that is non-degenerate in both variables is perfect** once one side has finite
length. If `E` is injective and `Hom_R(R ⧸ 𝔪, E)` has length one for every maximal ideal `𝔪`, and
`f : M → Hom_R(N, E)` and its flip `N → Hom_R(M, E)` are injective with `N` of finite length, then
`M` has finite length and both maps are bijective. -/
theorem bijective_of_injective_of_injective_flip {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N →ₗ[R] E} (hf : Function.Injective f)
    (hf' : Function.Injective f.flip) (hN : IsFiniteLength R N) :
    IsFiniteLength R M ∧ Function.Bijective f ∧ Function.Bijective f.flip := by
  have hN' : Module.length R N ≠ ⊤ := Module.length_ne_top_iff.mpr hN
  -- `length M ≤ length D(N) = length N`, and symmetrically.
  have hMN : Module.length R M = Module.length R N :=
    le_antisymm
      ((Module.length_le_of_injective f hf).trans
        (length_linearMap_of_forall_isMaximal hE N).le)
      ((Module.length_le_of_injective f.flip hf').trans
        (length_linearMap_of_forall_isMaximal hE M).le)
  have hM' : Module.length R M ≠ ⊤ := hMN ▸ hN'
  refine ⟨Module.length_ne_top_iff.mp hM', ⟨hf, surjective_of_injective_of_length_eq hf hM' ?_⟩,
    ⟨hf', surjective_of_injective_of_length_eq hf' hN' ?_⟩⟩ <;>
    rw [length_linearMap_of_forall_isMaximal hE, hMN]

end Cogenerator

end TauCeti
