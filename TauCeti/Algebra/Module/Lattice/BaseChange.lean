/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.TensorProduct.Rearrange
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Extending full lattices along a change of coefficients

Let `f : V →ₗ[K] W` exhibit `W` as the scalar extension of `V` from `K` to `F`.
Given coefficient rings `R → S` acting compatibly on these modules, the extended
lattice of `L` is the `S`-span of `f '' L` in `W`. When `F` is the total ring of fractions of
`S`, this construction takes full lattices to full lattices. In particular the `S`-span of a full
`R`-lattice in `V` is a full `S`-lattice when `K` is also the total ring of fractions of `S`
(`Submodule.isFullLattice_span_of_isFractionRing`). In the other direction, a full `S`-lattice is a
full `R`-lattice when `R → S` is surjective
(`Submodule.IsFullLattice.restrictScalars_of_surjective`). In particular two coefficient
rings that are isomorphic, compatibly with their maps to `F`, have the same full lattices
(`Submodule.exists_coe_eq_of_ringEquiv`).

An integral basis of `L` gives a basis of the extended lattice whose vectors are
the images under `f` of the original basis vectors. This lets one compute with
several lattices after extending their common ambient space.

Two facts need neither fields nor full lattices, only that `V` is the scalar extension `K ⊗[R] L` of
`L`. Then `W` is the scalar extension `F ⊗[S] L'` of the extended lattice `L'`
(`IsBaseChange.subtype_span_image`). And a semilinear endomorphism of `W` compatible with one of `V`
that maps `L` bijectively onto itself maps `L'` bijectively onto itself
(`IsBaseChange.bijOn_span_image`), if it is semilinear for a bijective endomorphism of `F` and the
coefficient endomorphisms of `R` and `S` are surjective.

If a free lattice `S` over `O` is first extended to an `O`-algebra `R`, and the result to an
`R`-algebra `L` over `K`, one obtains the scalar extension of the ambient space from `K` to `L`,
naturally in `S` (`Submodule.baseChangeBaseChangeEquiv`). For any submodule `S` that spans the
ambient space over `K`, generators of `S` over `O` give generators of this scalar extension over `L`
(`Submodule.span_range_one_tmul_eq_top`).
-/

public section

open Module Submodule

variable {R S K F V W ι : Type*} [CommRing R] [CommRing S] [CommRing K]
  [Algebra R K] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup W] [Module R W] [Module K W] [Module S W]
  [IsScalarTower R K W] [IsScalarTower R S W] {f : V →ₗ[K] W} {L : Submodule R V}

section Basis

variable [CommRing F] [Algebra K F] [Module F W] [IsScalarTower K F W]

/-- The extended lattice is spanned by the scalar extension of any lattice basis. -/
theorem Module.Basis.span_image_eq_span_range_isBaseChange [L.IsFullLattice K]
    (b : Basis ι R L) (hf : IsBaseChange F f) :
    span S (f '' (L : Set V)) = span S (Set.range (hf.basis (b.extendOfIsFullLattice K))) := by
  conv_lhs => rw [← b.span_range_extendOfIsFullLattice (K := K),
    ← f.coe_restrictScalars R, ← Submodule.map_coe, Submodule.map_span, span_span_of_tower,
    ← Set.range_comp]
  congr 2
  ext i
  simp [IsBaseChange.basis_apply]

variable [Algebra S F] [IsDomain S] [Nontrivial F] [IsTorsionFree S F] [IsScalarTower S F W]

/-- The integral basis of the extended lattice obtained by applying the base change map
to the given basis vectors. -/
noncomputable def Module.Basis.baseChangeOfIsFullLattice [L.IsFullLattice K]
    (b : Basis ι R L) (hf : IsBaseChange F f) : Basis ι S (span S (f '' (L : Set V))) :=
  ((hf.basis (b.extendOfIsFullLattice K)).restrictScalars S).map
    (LinearEquiv.ofEq _ _ (b.span_image_eq_span_range_isBaseChange hf).symm)

@[simp]
theorem Module.Basis.baseChangeOfIsFullLattice_apply [L.IsFullLattice K]
    (b : Basis ι R L) (hf : IsBaseChange F f) (i : ι) :
    (b.baseChangeOfIsFullLattice (S := S) hf i : W) = f (b i) := by
  simp [baseChangeOfIsFullLattice, IsBaseChange.basis_apply]

end Basis

variable [CommRing F] [Algebra K F] [Module F W] [IsScalarTower K F W]
  [Algebra S F] [IsScalarTower S F W] [IsFractionRing S F]

/-- The span over the new coefficient ring of the image of a full lattice is full in
the scalar extension of its ambient space. -/
theorem IsBaseChange.isFullLattice_span_image (hf : IsBaseChange F f)
    (L : Submodule R V) [L.IsFullLattice K] : (span S (f '' (L : Set V))).IsFullLattice F := by
  obtain ⟨s, hs⟩ := IsLattice.fg K L
  rw [← hs, ← f.coe_restrictScalars R, ← Submodule.map_coe, Submodule.map_span,
    span_span_of_tower, LinearMap.coe_restrictScalars]
  apply isFullLattice_span (s.finite_toSet.image _)
  have h := IsFullLattice.span_eq_top (A := K) (M := L)
  rw [← hs, span_span_of_tower] at h
  rw [← span_span_of_tower K, span_image, h, Submodule.map_top]
  exact hf.span_range_eq_top

/-- The `S`-span of a full `R`-lattice is a full `S`-lattice, when `K` is also the total ring of
fractions of `S`. -/
instance Submodule.isFullLattice_span_of_isFractionRing [Module S V] [Algebra S K]
    [IsScalarTower S K V] [IsScalarTower R S V] [IsFractionRing S K] (L : Submodule R V)
    [L.IsFullLattice K] : (span S (L : Set V)).IsFullLattice K := by
  simpa using (IsBaseChange.ofEquiv (LinearEquiv.refl K V)).isFullLattice_span_image (S := S) L

/-- A full lattice over `B` is a full lattice over every ring `A` that maps onto `B`, compatibly
with the scalar actions. -/
theorem Submodule.IsFullLattice.restrictScalars_of_surjective {A B E W : Type*} [CommRing A]
    [CommRing B] [CommRing E] [Algebra A B] [Algebra A E] [Algebra B E] [AddCommGroup W]
    [Module A W] [Module B W] [Module E W]
    [IsScalarTower A B W] [IsScalarTower A E W] [IsScalarTower B E W]
    (h : Function.Surjective (algebraMap A B)) (Λ : Submodule B W) [Λ.IsFullLattice E] :
    (Λ.restrictScalars A).IsFullLattice E where
  fg := (IsLattice.fg E Λ).restrictScalars_of_surjective h
  linearIndepOn s hs h' := IsLattice.linearIndepOn (M := Λ) s hs <|
    h'.map_of_surjective_injective (algebraMap A B) (.id W) h (fun _ ↦ id)
      fun a x ↦ (algebraMap_smul B a x).symm
  span_eq_top := IsFullLattice.span_eq_top (A := E) (M := Λ)

/-- For coefficient rings `A ≃ B` isomorphic compatibly with their maps to `E`, a `B`-submodule of
an `E`-module is, as a set, an `A`-submodule, and it is a full lattice over `A` if it is one over
`B`. -/
theorem Submodule.exists_coe_eq_of_ringEquiv {A B E W : Type*} [CommRing A] [CommRing B]
    [CommRing E] [Algebra A E] [Algebra B E] [AddCommGroup W] [Module A W] [Module B W] [Module E W]
    [IsScalarTower A E W] [IsScalarTower B E W] (e : A ≃+* B)
    (he : ∀ a, algebraMap B E (e a) = algebraMap A E a) (Λ : Submodule B W) :
    ∃ Λ' : Submodule A W, (Λ' : Set W) = Λ ∧ (Λ.IsFullLattice E → Λ'.IsFullLattice E) := by
  let : Algebra A B := e.toRingHom.toAlgebra
  have : IsScalarTower A B W := .of_algebraMap_smul fun a x ↦ by
    rw [← algebraMap_smul E a x, ← algebraMap_smul E (algebraMap A B a) x, ← he,
      RingHom.algebraMap_toAlgebra, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact ⟨Λ.restrictScalars A, coe_restrictScalars A Λ,
    fun _ ↦ IsFullLattice.restrictScalars_of_surjective e.surjective Λ⟩

section Submodule

variable {R S K F V W : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring K] [CommSemiring F]
  [Algebra R K] [Algebra R S] [Algebra K F] [Algebra S F] [Algebra R F]
  [IsScalarTower R K F] [IsScalarTower R S F]
  [AddCommMonoid V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommMonoid W] [Module R W] [Module K W] [Module S W] [Module F W]
  [IsScalarTower R K W] [IsScalarTower R S W] [IsScalarTower K F W] [IsScalarTower S F W]
  [IsScalarTower R F W] {f : V →ₗ[K] W} {L : Submodule R V}

/-- If `V` is the scalar extension of `L`, then `W` is the scalar extension of the extended lattice
of `L`. No flatness is needed. -/
theorem IsBaseChange.subtype_span_image (hf : IsBaseChange F f) (hL : IsBaseChange K L.subtype) :
    IsBaseChange F (span S (f '' (L : Set V))).subtype := by
  have hg : IsBaseChange F (f.restrictScalars R ∘ₗ L.subtype) := hL.comp hf
  refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ h ↦ ?_
  let : Module R Q := Module.compHom Q (algebraMap R S)
  have : IsScalarTower R S Q := IsScalarTower.of_compHom R S Q
  have : IsScalarTower R F Q := .of_algebraMap_smul fun r x ↦ by
    rw [IsScalarTower.algebraMap_apply R S F, algebraMap_smul, algebraMap_smul]
  have mem (x : L) : f x ∈ span S (f '' (L : Set V)) :=
    subset_span (Set.mem_image_of_mem f x.property)
  -- The only possible lift is determined by its values on the image of `L`.
  let g : L →ₗ[R] Q :=
    { toFun x := h ⟨f x, mem x⟩
      map_add' x y := by
        rw [← map_add]
        exact congrArg h (Subtype.ext (by simp))
      map_smul' r x := by
        rw [RingHom.id_apply, ← h.map_smul_of_tower]
        exact congrArg h (Subtype.ext (by simp)) }
  have hlift (x : L) : hg.lift g (f x) = h ⟨f x, mem x⟩ := by simpa [g] using hg.lift_eq g x
  refine ⟨hg.lift g, LinearMap.ext_on span_span_coe_preimage ?_,
    fun g' hg' ↦ hg.algHom_ext _ _ fun x ↦ ?_⟩
  · rintro ⟨_, _⟩ ⟨y, hy, rfl⟩
    simpa using hlift ⟨y, hy⟩
  · simpa [hlift] using LinearMap.congr_fun hg' ⟨f x, mem x⟩

omit [Algebra R S] [IsScalarTower R S F] [IsScalarTower R S W] in
/-- Let `V` be the scalar extension of `L`, and let `θ` be a semilinear endomorphism of `V` that
maps `L` bijectively onto itself. If all the coefficient endomorphisms are compatible, those of `R`
and `S` are surjective and the one of `F` is bijective, then the endomorphism `Θ` of `W` that
extends `θ` maps the extended lattice of `L` bijectively onto itself. -/
theorem IsBaseChange.bijOn_span_image (hf : IsBaseChange F f) (hL : IsBaseChange K L.subtype)
    {ρ : R →+* R} (hρ : Function.Surjective ρ) {ρ' : S →+* S} [RingHomSurjective ρ']
    {σ : K →+* K} {τ : F →+* F} (hτb : Function.Bijective τ)
    (hσ : ∀ r, σ (algebraMap R K r) = algebraMap R K (ρ r))
    (hτ : ∀ a, τ (algebraMap K F a) = algebraMap K F (σ a))
    (hτ' : ∀ s, τ (algebraMap S F s) = algebraMap S F (ρ' s))
    {θ : V →ₛₗ[σ] V} {Θ : W →ₛₗ[τ] W} (hΘ : ∀ x, Θ (f x) = f (θ x))
    (h : Set.BijOn θ L L) :
    Set.BijOn Θ (span S (f '' (L : Set V))) (span S (f '' (L : Set V))) := by
  have himage : Θ '' span S (f '' (L : Set V)) = span S (f '' (L : Set V)) := by
    rw [← Θ.coe_restrictScalarsₛₗ hτ', ← map_coe, map_span, ← Set.image_comp,
      show Θ.restrictScalarsₛₗ hτ' ∘ f = f ∘ θ from funext <| by simpa using hΘ, Set.image_comp,
      h.image_eq]
  have hg : IsBaseChange F (f.restrictScalars R ∘ₗ L.subtype) := hL.comp hf
  have hθ : Set.BijOn (θ.restrictScalarsₛₗ hσ) L L := by simpa using h
  have hbij : Function.Bijective Θ :=
    hg.bijective_of_bijective hg hρ hτb
      (fun r ↦ by simp only [IsScalarTower.algebraMap_apply R K F, hτ, hσ])
      ((LinearMap.bijective_restrict_iff fun _ hx ↦ hθ.mapsTo hx).2 hθ) (fun x ↦ by simp [hΘ])
  simpa only [himage] using hbij.injective.bijOn_image (s := span S (f '' (L : Set V)))

end Submodule

namespace Submodule

open TensorProduct

variable {O K V : Type*} (R L : Type*) [CommRing O] [CommRing K] [Algebra O K] [AddCommGroup V]
  [Module O V] [Module K V] [IsScalarTower O K V] [CommRing R] [Algebra O R] [CommRing L]
  [Algebra O L] [Algebra K L] [Algebra R L] [IsScalarTower O K L] [IsScalarTower O R L]

variable (K) in
/-- **Extending a lattice through an intermediate ring.** Let `S` be a free full `O`-lattice in the
module `V` over `K`, and let `R → L` be a map of `O`-algebras with `L` a `K`-algebra. Then
`L ⊗[R] (R ⊗[O] S)` is `L ⊗[K] V`, and `x ⊗ (r ⊗ v)` corresponds to `r x ⊗ v`. The ring `R` need not
be contained in `L`. -/
noncomputable def baseChangeBaseChangeEquiv (S : Submodule O V) [Module.Free O S]
    [S.IsFullLattice K] :
    L ⊗[R] (R ⊗[O] S) ≃ₗ[L] L ⊗[K] V :=
  AlgebraTensorModule.baseChangeBaseChangeComm O R K L S ≪≫ₗ
    (S.rationalizationEquiv (K := K)).baseChange K L _ _

variable {R L}

/-- `baseChangeBaseChangeEquiv` sends `x ⊗ (r ⊗ v)` to `r x ⊗ v`. -/
@[simp]
theorem baseChangeBaseChangeEquiv_tmul (S : Submodule O V) [Module.Free O S] [S.IsFullLattice K]
    (x : L) (r : R) (v : S) :
    S.baseChangeBaseChangeEquiv K R L (x ⊗ₜ (r ⊗ₜ v)) = (r • x) ⊗ₜ (v : V) := by
  simp [baseChangeBaseChangeEquiv]

/-- The inverse of `baseChangeBaseChangeEquiv` sends `x ⊗ v`, for `v` in the lattice, to
`x ⊗ (1 ⊗ v)`. -/
@[simp]
theorem baseChangeBaseChangeEquiv_symm_tmul_coe (S : Submodule O V) [Module.Free O S]
    [S.IsFullLattice K] (x : L) (v : S) :
    (S.baseChangeBaseChangeEquiv K R L).symm (x ⊗ₜ (v : V)) = x ⊗ₜ (1 ⊗ₜ v) := by
  rw [LinearEquiv.symm_apply_eq, baseChangeBaseChangeEquiv_tmul, one_smul]

/-- **Naturality.** If the `K`-linear map `g` between the ambient modules restricts to a map `f`
between two lattices, the equivalences `baseChangeBaseChangeEquiv` carry the extension of `f` to
that of `g`. -/
theorem baseChangeBaseChangeEquiv_baseChange {V' : Type*} [AddCommGroup V'] [Module O V']
    [Module K V'] [IsScalarTower O K V'] {S : Submodule O V} {S' : Submodule O V'}
    [Module.Free O S] [S.IsFullLattice K] [Module.Free O S'] [S'.IsFullLattice K]
    (f : S →ₗ[O] S') (g : V →ₗ[K] V') (h : ∀ v, (f v : V') = g v) (x : L ⊗[R] (R ⊗[O] S)) :
    S'.baseChangeBaseChangeEquiv K R L ((f.baseChange R).baseChange L x) =
      g.baseChange L (S.baseChangeBaseChangeEquiv K R L x) := by
  suffices (S'.baseChangeBaseChangeEquiv K R L).toLinearMap ∘ₗ (f.baseChange R).baseChange L =
      g.baseChange L ∘ₗ (S.baseChangeBaseChangeEquiv K R L).toLinearMap from
    LinearMap.congr_fun this x
  ext v
  simp [h]

/-- If the `O`-submodule `S` spans `W` over `K`, elements `b k` which generate `S` over `O` give a
spanning family `1 ⊗ b k` of `L ⊗[K] W` over every `K`-algebra `L`. In particular this holds for the
full lattices and for the orders of a `K`-algebra. -/
theorem span_range_one_tmul_eq_top {O K W κ : Type*} [CommSemiring O] [CommSemiring K]
    [Algebra O K] [AddCommMonoid W] [Module O W] [Module K W] [IsScalarTower O K W] (L : Type*)
    [Semiring L] [Algebra K L] {S : Submodule O W} (hS : span K (S : Set W) = ⊤) {b : κ → S}
    (hb : span O (Set.range b) = ⊤) :
    span L (Set.range fun k ↦ (1 : L) ⊗ₜ[K] (b k : W)) = ⊤ := by
  have h : span O (Set.range fun k ↦ (b k : W)) = S := by
    have := congrArg (map S.subtype) hb
    rwa [map_span, ← Set.range_comp, map_top, range_subtype] at this
  refine TauCeti.span_one_tmul_eq_top ?_
  rw [← span_span_of_tower O, h, hS]

end Submodule
