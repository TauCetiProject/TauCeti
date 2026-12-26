/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Torsor

import TauCeti.AlgebraicGeometry.Descent.Morphism
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Galois descent of morphisms of schemes

Let `q : U ⟶ M` be a morphism of schemes whose kernel pair is the disjoint union of the graphs of
a family `ρ i : U ⟶ U`, that is, `∐ᵢ U` with the maps `Sigma.desc (fun _ ↦ 𝟙 U)` and
`Sigma.desc ρ` is a pullback of `q` along itself. Let `X` be a scheme over `M` and
`P = X ×_M U` its base change, with projections `π : P ⟶ X` and `s : P ⟶ U`, and let
`σ i : P ⟶ P` be the base change of `ρ i`, so that `σ i ≫ π = π` and `σ i ≫ s = s ≫ ρ i`. Two
points `a, b` of `P` with the same image in `X` are related Zariski locally on their source by
some `σ i` (`AlgebraicGeometry.Scheme.exists_openCover_comp_eq_comp_of_isPullback_sigmaDesc`):
the pair `(a ≫ s, b ≫ s)` lands in the kernel pair `∐ᵢ U` of `q`, and over the component of `i`
one has `b = a ≫ σ i`. Hence, if `π` is an effective epimorphism, for instance if `q` is
surjective, flat and quasi-compact (`AlgebraicGeometry.Scheme.effectiveEpi_of_isPullback_of_flat`),
a morphism `h : P ⟶ Z` to any scheme invariant under every `σ i` factors uniquely through `π`
(`AlgebraicGeometry.Scheme.existsUnique_comp_eq_of_isPullback_sigmaDesc`). Consequently a
morphism `P ⟶ Q` over `U` to the base change `Q` of a scheme `Y` over `M` that commutes with the
two actions is the base change of a unique morphism `X ⟶ Y` over `M`
(`AlgebraicGeometry.Scheme.existsUnique_comp_eq_and_comp_eq_comp_of_isPullback_sigmaDesc`).

The main instance is a finite étale `G`-torsor `A` over a ring `R`
(`TauCeti.Algebra.IsFiniteEtaleTorsor`), for instance a finite Galois extension `L / K` of
fields with `G = Gal(L/K)`. There the kernel pair of `Spec A ⟶ Spec R` is the disjoint union of
the graphs of the automorphisms `specComap A G g`
(`TauCeti.AffineInvariantQuotient.isPullback_specComap_of_isFiniteEtaleTorsor`), and
`Spec A ⟶ Spec R` is faithfully flat, so its base change `X_A ⟶ X` is an effective
epimorphism. Hence a `G`-invariant morphism out of `X_A` descends to `X`
(`AlgebraicGeometry.Scheme.existsUnique_comp_eq_of_isFiniteEtaleTorsor`), and a
`G`-equivariant morphism `X_A ⟶ Y_A` over `Spec A` descends to a unique morphism `X ⟶ Y` over
`Spec R` (`AlgebraicGeometry.Scheme.existsUnique_comp_eq_and_comp_eq_comp_of_isFiniteEtaleTorsor`).
No finiteness or separatedness hypothesis is imposed on `X`, `Y` or `Z`.

If `π` is étale and surjective, it is enough that the `σ i` permute the points of `P` with values in
algebraically closed fields transitively over `X`
(`AlgebraicGeometry.Scheme.existsUnique_comp_eq_of_etale_of_transitive`), with no condition on
the overlaps of the graphs of the `σ i`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1.
* [The Stacks Project, Tag 023Q](https://stacks.math.columbia.edu/tag/023Q), morphisms of
  schemes descend along fpqc coverings.
-/

public section

open CategoryTheory Limits TauCeti.AffineInvariantQuotient

universe u v

namespace AlgebraicGeometry.Scheme

section KernelPair

variable {U M X P Z : Scheme.{u}} {ι : Type v} [Small.{u} ι] {q : U ⟶ M} {ρ : ι → (U ⟶ U)}
  {f : X ⟶ M} {π : P ⟶ X} {s : P ⟶ U}

/-- **Points with the same image are locally related.** Let the kernel pair of `q : U ⟶ M` be the
disjoint union of the graphs of `ρ i`, and let `P` be the base change of `q` along `f : X ⟶ M`,
with an endomorphism `σ i` over `X` lifting each `ρ i`. Two morphisms `a b : T ⟶ P` with the same
image in `X` are related on an open cover of `T`: on each of its members, `b = a ≫ σ i` for some
`i`. -/
theorem exists_openCover_comp_eq_comp_of_isPullback_sigmaDesc
    (hpb : IsPullback (Sigma.desc fun _ ↦ 𝟙 U) (Sigma.desc ρ) q q) (hP : IsPullback π s f q)
    (σ : ι → (P ⟶ P)) (hσπ : ∀ i, σ i ≫ π = π) (hσs : ∀ i, σ i ≫ s = s ≫ ρ i)
    {T : Scheme.{u}} (a b : T ⟶ P) (hab : a ≫ π = b ≫ π) :
    ∃ 𝒱 : T.OpenCover.{v}, ∀ k, ∃ i, 𝒱.f k ≫ b = 𝒱.f k ≫ a ≫ σ i := by
  have hs : (a ≫ s) ≫ q = (b ≫ s) ≫ q := by
    simp only [Category.assoc, ← hP.w, reassoc_of% hab]
  -- Over the component of `i` in `∐ᵢ U`, the morphisms `b` and `a ≫ σ i` have the same two
  -- projections.
  have key {W : Scheme.{u}} (j : W ⟶ T) (c : W ⟶ U) (i : ι)
      (hc : c ≫ Sigma.ι (fun _ : ι ↦ U) i = j ≫ hpb.lift _ _ hs) : j ≫ b = j ≫ a ≫ σ i := by
    have ha : j ≫ a ≫ s = c := by
      simpa using congr($hc.symm ≫ Sigma.desc fun _ ↦ 𝟙 U)
    have hb : j ≫ b ≫ s = c ≫ ρ i := by
      simpa using congr($hc.symm ≫ Sigma.desc ρ)
    refine hP.hom_ext ?_ ?_
    · simp only [Category.assoc, hσπ, hab]
    · simp only [Category.assoc, hσs, hb, reassoc_of% ha]
  -- Pull back the cover of `∐ᵢ U` by its components along `(a ≫ s, b ≫ s) : T ⟶ ∐ᵢ U`, adapting
  -- the argument of `TauCeti.AlgebraicGeometry.Spaces.quotientSheaf.relSieve_mem_of_isPullback`.
  -- The members of `sigmaOpenCover` are by definition the coproduct inclusions, and its index
  -- type is `ι`, so `pullbackHom_map` is the hypothesis of `key`.
  let 𝒰 := sigmaOpenCover fun _ : ι ↦ U
  exact ⟨𝒰.pullback₁ (hpb.lift _ _ hs), fun (k : ι) ↦
    ⟨k, key _ (𝒰.pullbackHom _ k) k (𝒰.pullbackHom_map _ k)⟩⟩

/-- **Descent of invariant morphisms along a quotient whose kernel pair is made of graphs.** Let
the kernel pair of `q : U ⟶ M` be the disjoint union of the graphs of `ρ i`, let `P` be the base
change of `q` along `f : X ⟶ M`, with projection `π : P ⟶ X` an effective epimorphism, and let
`σ i` be the endomorphism of `P` over `X` lifting `ρ i`. Then every morphism `h : P ⟶ Z`
invariant under all `σ i` factors uniquely through `π`. -/
theorem existsUnique_comp_eq_of_isPullback_sigmaDesc
    (hpb : IsPullback (Sigma.desc fun _ ↦ 𝟙 U) (Sigma.desc ρ) q q) (hP : IsPullback π s f q)
    [EffectiveEpi π] (σ : ι → (P ⟶ P)) (hσπ : ∀ i, σ i ≫ π = π)
    (hσs : ∀ i, σ i ≫ s = s ≫ ρ i) (h : P ⟶ Z) (hh : ∀ i, σ i ≫ h = h) :
    ∃! h₀ : X ⟶ Z, π ≫ h₀ = h := by
  have he : ∀ {T : Scheme.{u}} (a b : T ⟶ P), a ≫ π = b ≫ π → a ≫ h = b ≫ h := by
    intro T a b hab
    obtain ⟨𝒱, h𝒱⟩ :=
      exists_openCover_comp_eq_comp_of_isPullback_sigmaDesc hpb hP σ hσπ hσs a b hab
    refine 𝒱.hom_ext _ _ fun k ↦ ?_
    obtain ⟨i, hi⟩ := h𝒱 k
    rw [reassoc_of% hi, hh]
  exact ⟨EffectiveEpi.desc π h he, EffectiveEpi.fac π h he,
    fun d hd ↦ EffectiveEpi.uniq π h he d hd⟩

/-- **Descent of equivariant morphisms along a quotient whose kernel pair is made of graphs.** Let
the kernel pair of `q : U ⟶ M` be the disjoint union of the graphs of `ρ i`, and let `P` be the
base change along `q` of a scheme `X` over `M`, with endomorphisms `σX i` over `X` lifting `ρ i`,
the projection `π : P ⟶ X` being an effective epimorphism. Let `Q` be a scheme over `U` with a
morphism `πY` to a scheme `Y` over `M` compatible with `q`, such as the base change of `Y`, and
with endomorphisms `σY i` over `Y`. A morphism `φ : P ⟶ Q` over `U` commuting with the `σX i` and
`σY i` comes from a unique morphism `φ₀ : X ⟶ Y` over `M`, in the sense that
`π ≫ φ₀ = φ ≫ πY`; when `Q` is the base change of `Y`, this says that `φ` is the base change of
`φ₀`. -/
theorem existsUnique_comp_eq_and_comp_eq_comp_of_isPullback_sigmaDesc {Y Q : Scheme.{u}}
    {fY : Y ⟶ M} {πY : Q ⟶ Y} {sY : Q ⟶ U}
    (hpb : IsPullback (Sigma.desc fun _ ↦ 𝟙 U) (Sigma.desc ρ) q q) (hP : IsPullback π s f q)
    (hQ : πY ≫ fY = sY ≫ q) [EffectiveEpi π]
    (σX : ι → (P ⟶ P)) (hσXπ : ∀ i, σX i ≫ π = π) (hσXs : ∀ i, σX i ≫ s = s ≫ ρ i)
    (σY : ι → (Q ⟶ Q)) (hσYπ : ∀ i, σY i ≫ πY = πY)
    (φ : P ⟶ Q) (hφs : φ ≫ sY = s) (hφσ : ∀ i, σX i ≫ φ = φ ≫ σY i) :
    ∃! φ₀ : X ⟶ Y, φ₀ ≫ fY = f ∧ π ≫ φ₀ = φ ≫ πY := by
  obtain ⟨φ₀, hφ₀, huniq⟩ := existsUnique_comp_eq_of_isPullback_sigmaDesc hpb hP σX hσXπ hσXs
    (φ ≫ πY) fun i ↦ by rw [reassoc_of% hφσ, hσYπ]
  refine ⟨φ₀, ⟨?_, hφ₀⟩, fun φ₁ hφ₁ ↦ huniq φ₁ hφ₁.2⟩
  -- The structure morphisms agree after composing with the epimorphism `π`.
  rw [← cancel_epi π, reassoc_of% hφ₀, hQ, reassoc_of% hφs, hP.w]

end KernelPair

section Torsor

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {G : Type v} [Group G] [Finite G]
  [MulSemiringAction G A] [SMulCommClass G R A] [TauCeti.Algebra.IsFiniteEtaleTorsor G R A]
  {X P Z : Scheme.{u}} {f : X ⟶ Spec (.of R)} {π : P ⟶ X} {s : P ⟶ Spec (.of A)}

/-- **Galois descent of invariant morphisms.** Let `A` be a finite étale `G`-torsor over `R`, for
instance a finite Galois extension of fields with its Galois group, let `P = X ×_{Spec R} Spec A`
be the base change of a scheme `X` over `Spec R`, and let `σ g : P ⟶ P` be the automorphism over
`X` lifting `specComap A G g`. Every morphism `h : P ⟶ Z` invariant under all `σ g` is the pullback
of a unique morphism `X ⟶ Z`. -/
theorem existsUnique_comp_eq_of_isFiniteEtaleTorsor
    (hP : IsPullback π s f (Spec.algebraMap R A)) (σ : G → (P ⟶ P)) (hσπ : ∀ g, σ g ≫ π = π)
    (hσs : ∀ g, σ g ≫ s = s ≫ specComap A G g) (h : P ⟶ Z) (hh : ∀ g, σ g ≫ h = h) :
    ∃! h₀ : X ⟶ Z, π ≫ h₀ = h :=
  have := (‹TauCeti.Algebra.IsFiniteEtaleTorsor G R A›).faithfullyFlat
  have := effectiveEpi_of_isPullback_of_flat hP
  existsUnique_comp_eq_of_isPullback_sigmaDesc
    (isPullback_specComap_of_isFiniteEtaleTorsor A G R) hP σ hσπ hσs h hh

/-- **Galois descent of equivariant morphisms.** Let `A` be a finite étale `G`-torsor over `R`, for
instance a finite Galois extension of fields with its Galois group, let `P` be the base change to
`Spec A` of a scheme `X` over `Spec R`, with automorphisms `σX g` over `X` lifting
`specComap A G g`, and let `Q` be a scheme over `Spec A` mapping to a scheme `Y` over `Spec R`,
such as the base change of `Y`, with automorphisms `σY g` over `Y`. A morphism `φ : P ⟶ Q` over
`Spec A` commuting with the `σX g` and `σY g` comes from a unique morphism `φ₀ : X ⟶ Y` over
`Spec R`, in the sense that `π ≫ φ₀ = φ ≫ πY`. -/
theorem existsUnique_comp_eq_and_comp_eq_comp_of_isFiniteEtaleTorsor {Y Q : Scheme.{u}}
    {fY : Y ⟶ Spec (.of R)} {πY : Q ⟶ Y} {sY : Q ⟶ Spec (.of A)}
    (hP : IsPullback π s f (Spec.algebraMap R A)) (hQ : πY ≫ fY = sY ≫ Spec.algebraMap R A)
    (σX : G → (P ⟶ P)) (hσXπ : ∀ g, σX g ≫ π = π) (hσXs : ∀ g, σX g ≫ s = s ≫ specComap A G g)
    (σY : G → (Q ⟶ Q)) (hσYπ : ∀ g, σY g ≫ πY = πY)
    (φ : P ⟶ Q) (hφs : φ ≫ sY = s) (hφσ : ∀ g, σX g ≫ φ = φ ≫ σY g) :
    ∃! φ₀ : X ⟶ Y, φ₀ ≫ fY = f ∧ π ≫ φ₀ = φ ≫ πY :=
  have := (‹TauCeti.Algebra.IsFiniteEtaleTorsor G R A›).faithfullyFlat
  have := effectiveEpi_of_isPullback_of_flat hP
  existsUnique_comp_eq_and_comp_eq_comp_of_isPullback_sigmaDesc
    (isPullback_specComap_of_isFiniteEtaleTorsor A G R) hP hQ σX hσXπ hσXs σY hσYπ φ hφs hφσ

end Torsor

section Transitive

/-- **Descent along an étale cover with transitive geometric fibres.** Let `π : P ⟶ X` be étale and
surjective, and let `σ i : P ⟶ P` be morphisms over `X` such that any two points of `P` with values
in the same algebraically closed field and the same image in `X` are related by some `σ i`. Then
every morphism `h : P ⟶ Z` invariant under all `σ i` factors uniquely through `π`. The kernel pair
of `π` is not assumed to be the disjoint union of the graphs of the `σ i`: these graphs are open in
it, and they cover it. -/
theorem existsUnique_comp_eq_of_etale_of_transitive {X P Z : Scheme.{u}} {π : P ⟶ X} [Etale π]
    [Surjective π] {ι : Type v} (σ : ι → (P ⟶ P)) (hσπ : ∀ i, σ i ≫ π = π)
    (hσ : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x y : Spec (.of K) ⟶ P),
      x ≫ π = y ≫ π → ∃ i, x ≫ σ i = y)
    (h : P ⟶ Z) (hh : ∀ i, σ i ≫ h = h) : ∃! h₀ : X ⟶ Z, π ≫ h₀ = h := by
  let t (i : ι) : P ⟶ pullback π π := pullback.lift (𝟙 P) (σ i) (by simp [hσπ])
  have (i : ι) : IsOpenImmersion (t i) :=
    (t i).isOpenImmersion_of_comp_eq_id (pullback.lift_fst _ _ _)
  let 𝒰 : (pullback π π).OpenCover :=
    { I₀ := ι
      X _ := P
      f := t
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun w ↦ ?_, this⟩
        let p := (pullback π π).fromSpecAlgebraicClosure w
        obtain ⟨i, hi⟩ := hσ _ (p ≫ pullback.fst π π) (p ≫ pullback.snd π π)
          (by simp only [Category.assoc, pullback.condition])
        have hp : (p ≫ pullback.fst π π) ≫ t i = p :=
          pullback.hom_ext (by simp [t]) (by simp only [Category.assoc] at hi; simp [t, hi])
        exact ⟨i, (p ≫ pullback.fst π π) (IsLocalRing.closedPoint _),
          (Scheme.Hom.comp_apply _ _ _).symm.trans
            ((congr($hp _)).trans (Scheme.fromSpecAlgebraicClosure_apply _ _ _))⟩ }
  have hw : pullback.fst π π ≫ h = pullback.snd π π ≫ h :=
    𝒰.hom_ext _ _ fun (i : ι) ↦ by simp [𝒰, t, hh]
  have he {T : Scheme.{u}} (a b : T ⟶ P) (hab : a ≫ π = b ≫ π) : a ≫ h = b ≫ h := by
    simpa using pullback.lift a b hab ≫= hw
  exact ⟨EffectiveEpi.desc π h he, EffectiveEpi.fac π h he,
    fun d hd ↦ EffectiveEpi.uniq π h he d hd⟩

end Transitive

end AlgebraicGeometry.Scheme
