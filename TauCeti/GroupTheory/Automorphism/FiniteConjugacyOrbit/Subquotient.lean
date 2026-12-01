/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.RepresentationTheory.Socle
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.RepresentationTheory.Intertwining

/-!
# Finite conjugacy orbits of characteristic subquotients, socle filtrations and semisimplifications

This file extends the closure properties of `TauCeti.HasFiniteConjugacyOrbitUnder` to
characteristic subquotients, the socle and socle filtration of a representation, and the
irreducible constituents of its semisimplification.

After bridging matrix-group homomorphisms (`Representation.ofGL`) and representation equivalences
to `HasFiniteConjugacyOrbitUnder`, we show that:
* any functorially defined characteristic subrepresentation family `F` and its quotient
  preserve `HasFiniteConjugacyOrbitUnder`
  (`TauCeti.HasFiniteConjugacyOrbitUnder.of_functorial_subrepresentation`,
  `TauCeti.HasFiniteConjugacyOrbitUnder.of_functorial_quotient`);
* in particular, over a field, `ρ.socle`, `(ρ.socle).quotient`, `ρ.socleFiltration n`,
  `(ρ.socleFiltration n).quotient`, and every graded piece `(ρ.socleFiltration n).quotient.socle`
  inherit finite conjugacy orbits from `ρ`;
* by `Representation.nonempty_equiv_semisimplification_comp`, `ρ.semisimplification` inherits
  `HasFiniteConjugacyOrbitUnder` from `ρ`;
* by Schur's lemma, every irreducible constituent of `ρ.semisimplification` (and in particular of
  `ρ` when `ρ` is semisimple) inherits `HasFiniteConjugacyOrbitUnder`.

## Main results

* `TauCeti.hasFiniteConjugacyOrbitUnder_ofGL_iff`,
  `TauCeti.HasFiniteConjugacyOrbitUnder.of_equiv`,
  `TauCeti.hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv`,
  `TauCeti.hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv`: bridge between
  `HasFiniteConjugacyOrbitUnder` and equivalence classes of representations.
* `TauCeti.HasFiniteConjugacyOrbitUnder.of_functorial_subrepresentation`,
  `TauCeti.HasFiniteConjugacyOrbitUnder.of_functorial_quotient`: functorial characteristic
  subrepresentations and quotients preserve finite conjugacy orbits.
* `TauCeti.HasFiniteConjugacyOrbitUnder.socle`, `.socle_quotient`, `.socleFiltration`,
  `.socleFiltration_quotient`, `.socleFiltration_graded`: finite conjugacy orbits for the socle,
  socle filtration, and semisimple graded pieces.
* `TauCeti.HasFiniteConjugacyOrbitUnder.semisimplification`: semisimplification preserves finite
  conjugacy orbits.
* `TauCeti.HasFiniteConjugacyOrbitUnder.of_intertwiningMap_semisimplification`,
  `TauCeti.HasFiniteConjugacyOrbitUnder.of_semisimplification_intertwiningMap`,
  `TauCeti.HasFiniteConjugacyOrbitUnder.of_intertwiningMap_of_isSemisimpleRepresentation`, and
  `TauCeti.HasFiniteConjugacyOrbitUnder.of_isSemisimpleRepresentation_intertwiningMap`: every
  irreducible constituent of `ρ.semisimplification` (and of a semisimple `ρ`) has finite conjugacy
  orbit.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Proposition 2.1.1 (p. 12) and §8.7 (p. 44).
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

section Bridge

open Matrix

/-- Passing between a matrix homomorphism `ρ : G →* GL n A` and its linear representation
`Representation.ofGL ρ` preserves and reflects `HasFiniteConjugacyOrbitUnder`. -/
theorem hasFiniteConjugacyOrbitUnder_ofGL_iff {G A n : Type*} [Group G] [CommSemiring A]
    [Fintype n] [DecidableEq n] {H : Subgroup (MulAut G)} (ρ : G →* GL n A) :
    HasFiniteConjugacyOrbitUnder H (Representation.ofGL ρ).asGroupHom ↔
      HasFiniteConjugacyOrbitUnder H ρ := by
  let e : GL n A ≃* (Module.End A (n → A))ˣ :=
    Units.mapEquiv (Matrix.toLinAlgEquiv' (R := A) (n := n)).toMulEquiv
  have hcomp : (Representation.ofGL ρ).asGroupHom = e.toMonoidHom.comp ρ :=
    MonoidHom.ext fun g ↦ Units.ext <| LinearMap.ext fun v ↦
      congrArg (· v) (Representation.ofGL_apply ρ g)
  rw [hcomp]
  exact MulEquiv.hasFiniteConjugacyOrbitUnder_comp_iff e ρ

/-- If every `H`-pullback of a representation `ρ` is equivalent to one of a finite family of
representations `σ i` (possibly on different carrier spaces `W i`), then `ρ.asGroupHom` has finite
conjugacy orbit under `H`. -/
theorem hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv {R G V : Type*} [CommSemiring R]
    [Group G] [AddCommMonoid V] [Module R V] {H : Subgroup (MulAut G)}
    (ρ : Representation R G V) {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)] (σ : ∀ i, Representation R G (W i))
    (hcover : ∀ φ ∈ H, ∃ i, Nonempty (_root_.Representation.Equiv (ρ.comp φ.toMonoidHom) (σ i))) :
    HasFiniteConjugacyOrbitUnder H ρ.asGroupHom := by
  classical
  let P (i : ι) : Prop :=
    ∃ φ ∈ H, Nonempty (_root_.Representation.Equiv (ρ.comp φ.toMonoidHom) (σ i))
  let rep : {i : ι // P i} → (G →* (Module.End R V)ˣ) := fun i ↦
    ρ.asGroupHom.comp i.property.choose.toMonoidHom
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨Set.range rep, Set.finite_range rep, fun φ hφ ↦ ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hcover φ hφ
  have hi : P i := ⟨φ, hφ, ⟨e⟩⟩
  let φ₀ : MulAut G := hi.choose
  obtain ⟨_, ⟨e₀⟩⟩ := hi.choose_spec
  let f : _root_.Representation.Equiv (ρ.comp φ.toMonoidHom) (ρ.comp φ₀.toMonoidHom) :=
    e.trans e₀.symm
  let u : (Module.End R V)ˣ := LinearMap.GeneralLinearGroup.ofLinearEquiv f.symm.toLinearEquiv
  refine ⟨rep ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, u, ?_⟩
  ext g v
  have hfv : f (ρ (φ g) v) = ρ (φ₀ g) (f v) := f.toIntertwiningMap.isIntertwining _ _ g v
  exact (f.symm_apply_apply (ρ (φ g) v)).symm.trans (congrArg f.symm hfv)

/-- A representation `ρ` has finite conjugacy orbit under `H` if and only if its `H`-pullbacks
fall into finitely many equivalence classes of representations on the same space. -/
theorem hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv {R G V : Type*}
    [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V] {H : Subgroup (MulAut G)}
    (ρ : Representation R G V) :
    HasFiniteConjugacyOrbitUnder H ρ.asGroupHom ↔
      ∃ S : Set (Representation R G V), S.Finite ∧
        ∀ φ ∈ H, ∃ σ ∈ S, Nonempty (_root_.Representation.Equiv (ρ.comp φ.toMonoidHom) σ) := by
  constructor
  · intro h
    obtain ⟨S, hS, hcover⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp h
    let ofHom (s : G →* (Module.End R V)ˣ) : Representation R G V :=
      (Units.coeHom (Module.End R V)).comp s
    refine ⟨ofHom '' S, hS.image ofHom, fun φ hφ ↦ ?_⟩
    obtain ⟨s, hs, u, hu⟩ := hcover φ hφ
    refine ⟨ofHom s, ⟨s, hs, rfl⟩, ⟨Representation.Equiv.mk
      (LinearMap.GeneralLinearGroup.toLinearEquiv u).symm fun g ↦ ?_⟩⟩
    ext v
    have hgu : ρ.asGroupHom (φ g) = u * s g * u⁻¹ := DFunLike.congr_fun hu g
    have hgu' := congrArg
      (fun (x : (Module.End R V)ˣ) ↦ ((u⁻¹ * x : (Module.End R V)ˣ) : V →ₗ[R] V) v) hgu
    simp only [← mul_assoc, inv_mul_cancel, one_mul, Units.val_mul, mul_apply_eq_comp] at hgu'
    exact hgu'
  · rintro ⟨S, hS, hcover⟩
    have : Finite S := hS.to_subtype
    exact hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv ρ (fun σ : S ↦ σ.val)
      fun φ hφ ↦ let ⟨σ, hσ, he⟩ := hcover φ hφ; ⟨⟨σ, hσ⟩, he⟩

/-- Equivalent representations simultaneously have finite conjugacy orbit under `H`. -/
theorem HasFiniteConjugacyOrbitUnder.of_equiv {R G V W : Type*} [CommSemiring R] [Group G]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] {H : Subgroup (MulAut G)}
    {ρ : Representation R G V} {σ : Representation R G W}
    (e : _root_.Representation.Equiv ρ σ) (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H σ.asGroupHom := by
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv ρ).mp hρ
  have : Finite S := hS.to_subtype
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv σ (fun τ : S ↦ τ.val)
    fun φ hφ ↦ ?_
  obtain ⟨τ, hτ, ⟨f⟩⟩ := hcover φ hφ
  let eφ : _root_.Representation.Equiv (σ.comp φ.toMonoidHom) (ρ.comp φ.toMonoidHom) :=
    _root_.Representation.Equiv.mk e.symm.toLinearEquiv fun g ↦ e.symm.isIntertwining' (φ g)
  exact ⟨⟨τ, hτ⟩, ⟨eφ.trans f⟩⟩

end Bridge

section CharacteristicSubquotient

namespace HasFiniteConjugacyOrbitUnder

section CommSemiring

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommGroup V] [Module k V]
  {H : Subgroup (MulAut G)} {ρ : Representation k G V}

/-- **Functorial characteristic subrepresentations preserve finite conjugacy orbits.** If `F`
associates a subrepresentation to every representation on `V` equivariantly under equivalences, and
is invariant under pullbacks along `H`, then `F ρ` has finite conjugacy orbit whenever `ρ` does. -/
theorem of_functorial_subrepresentation
    (F : ∀ σ : Representation k G V, Subrepresentation σ)
    (h_equiv : ∀ {σ₁ σ₂ : Representation k G V} (e : σ₁.Equiv σ₂) (v : V),
      v ∈ F σ₁ ↔ e v ∈ F σ₂)
    (h_aut : ∀ φ ∈ H, (F (ρ.comp φ.toMonoidHom)).toSubmodule = (F ρ).toSubmodule)
    (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H (F ρ).toRepresentation.asGroupHom := by
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv ρ).mp hρ
  have : Finite S := hS.to_subtype
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv (F ρ).toRepresentation
    (W := fun σ : S ↦ ↥(F σ.val).toSubmodule)
    (fun σ : S ↦ (F σ.val).toRepresentation) fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, ⟨e⟩⟩ := hcover φ hφ
  let e_sub : _root_.Representation.Equiv ((F ρ).toRepresentation.comp φ.toMonoidHom)
      (F (ρ.comp φ.toMonoidHom)).toRepresentation :=
    Subrepresentation.equivOfToSubmoduleEq ((F ρ).res φ.toMonoidHom)
      (F (ρ.comp φ.toMonoidHom)) (h_aut φ hφ).symm
  let e_fun : (F (ρ.comp φ.toMonoidHom)).toRepresentation.Equiv (F σ).toRepresentation :=
    Representation.Equiv.mk
      (e.toLinearEquiv.ofSubmodules (F (ρ.comp φ.toMonoidHom)).toSubmodule
        (F σ).toSubmodule (by
          ext w
          rw [Submodule.mem_map]
          exact ⟨fun ⟨v, hv, hvw⟩ ↦ (hvw : e v = w) ▸ (h_equiv e v).mp hv, fun hw ↦
            ⟨e.symm w, (h_equiv e (e.symm w)).mpr (by rw [e.apply_symm_apply]; exact hw),
              e.apply_symm_apply w⟩⟩))
      fun g ↦ LinearMap.ext fun ⟨v, _hv⟩ ↦ by
        apply Subtype.ext
        exact e.toIntertwiningMap.isIntertwining _ _ g v
  exact ⟨⟨σ, hσ⟩, ⟨e_sub.trans e_fun⟩⟩

end CommSemiring

section CommRing

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {H : Subgroup (MulAut G)} {ρ : Representation k G V}

/-- **Functorial characteristic quotients preserve finite conjugacy orbits.** Under the same
hypotheses as `of_functorial_subrepresentation`, `(F ρ).quotient` has finite conjugacy orbit
whenever `ρ` does. -/
theorem of_functorial_quotient
    (F : ∀ σ : Representation k G V, Subrepresentation σ)
    (h_equiv : ∀ {σ₁ σ₂ : Representation k G V} (e : σ₁.Equiv σ₂) (v : V),
      v ∈ F σ₁ ↔ e v ∈ F σ₂)
    (h_aut : ∀ φ ∈ H, (F (ρ.comp φ.toMonoidHom)).toSubmodule = (F ρ).toSubmodule)
    (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H (F ρ).quotient.asGroupHom := by
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv ρ).mp hρ
  have : Finite S := hS.to_subtype
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv (F ρ).quotient
    (W := fun σ : S ↦ V ⧸ (F σ.val).toSubmodule)
    (fun σ : S ↦ (F σ.val).quotient) fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, ⟨e⟩⟩ := hcover φ hφ
  let e_quot : _root_.Representation.Equiv ((F ρ).quotient.comp φ.toMonoidHom)
      (F (ρ.comp φ.toMonoidHom)).quotient :=
    Subrepresentation.quotientEquivOfToSubmoduleEq
      (ρ₁ := (F ρ).res φ.toMonoidHom) (ρ₂ := F (ρ.comp φ.toMonoidHom)) (h_aut φ hφ).symm
  let q_fun : (F (ρ.comp φ.toMonoidHom)).quotient.Equiv (F σ).quotient :=
    Representation.Equiv.mk
      (LinearEquiv.ofBijective
        ((F (ρ.comp φ.toMonoidHom)).toSubmodule.mapQ (F σ).toSubmodule
          e.toLinearMap fun v hv ↦ (h_equiv e v).mp hv)
        ⟨fun x y h ↦ by
          obtain ⟨x₀, rfl⟩ := (F (ρ.comp φ.toMonoidHom)).toSubmodule.mkQ_surjective x
          obtain ⟨y₀, rfl⟩ := (F (ρ.comp φ.toMonoidHom)).toSubmodule.mkQ_surjective y
          have h' : (F σ).toSubmodule.mkQ (e x₀) = (F σ).toSubmodule.mkQ (e y₀) := h
          simp only [Submodule.mkQ_apply, Submodule.Quotient.eq] at h' ⊢
          rw [← map_sub] at h'
          exact (h_equiv e (x₀ - y₀)).mpr h',
        fun y ↦ by
          obtain ⟨y₀, rfl⟩ := (F σ).toSubmodule.mkQ_surjective y
          refine ⟨(F (ρ.comp φ.toMonoidHom)).toSubmodule.mkQ (e.symm y₀), ?_⟩
          exact congrArg (F σ).toSubmodule.mkQ (e.apply_symm_apply y₀)⟩)
      fun g ↦ LinearMap.ext fun x ↦ by
        obtain ⟨v, rfl⟩ := (F (ρ.comp φ.toMonoidHom)).toSubmodule.mkQ_surjective x
        exact congrArg (F σ).toSubmodule.mkQ (e.toIntertwiningMap.isIntertwining _ _ g v)
  exact ⟨⟨σ, hσ⟩, ⟨e_quot.trans q_fun⟩⟩

end CommRing

section Field

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {H : Subgroup (MulAut G)} {ρ : Representation k G V}

/-- **The socle of a representation with finite conjugacy orbit has finite conjugacy orbit.** -/
theorem socle (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H ρ.socle.toRepresentation.asGroupHom :=
  of_functorial_subrepresentation (fun σ ↦ σ.socle)
    (fun e v ↦ e.mem_socle_iff v) (fun φ _ ↦ φ.toMonoidHom.socle_comp_of_surjective φ.surjective ρ)
    hρ

/-- **The quotient by the socle of a representation with finite conjugacy orbit has finite
conjugacy orbit.** -/
theorem socle_quotient (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H ρ.socle.quotient.asGroupHom :=
  of_functorial_quotient (fun σ ↦ σ.socle)
    (fun e v ↦ e.mem_socle_iff v) (fun φ _ ↦ φ.toMonoidHom.socle_comp_of_surjective φ.surjective ρ)
    hρ

/-- **Every step of the socle filtration has finite conjugacy orbit.** -/
theorem socleFiltration (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) (n : ℕ) :
    HasFiniteConjugacyOrbitUnder H (ρ.socleFiltration n).toRepresentation.asGroupHom :=
  of_functorial_subrepresentation (fun σ ↦ σ.socleFiltration n)
    (fun e v ↦ e.mem_socleFiltration_iff n v)
    (fun φ _ ↦ φ.toMonoidHom.socleFiltration_comp_of_surjective φ.surjective ρ n) hρ

/-- **Every quotient by a step of the socle filtration has finite conjugacy orbit.** -/
theorem socleFiltration_quotient (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) (n : ℕ) :
    HasFiniteConjugacyOrbitUnder H (ρ.socleFiltration n).quotient.asGroupHom :=
  of_functorial_quotient (fun σ ↦ σ.socleFiltration n)
    (fun e v ↦ e.mem_socleFiltration_iff n v)
    (fun φ _ ↦ φ.toMonoidHom.socleFiltration_comp_of_surjective φ.surjective ρ n) hρ

/-- **Every consecutive semisimple graded piece of the socle filtration has finite conjugacy
orbit.** -/
theorem socleFiltration_graded (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) (n : ℕ) :
    HasFiniteConjugacyOrbitUnder H
      ((ρ.socleFiltration n).quotient.socle).toRepresentation.asGroupHom :=
  (hρ.socleFiltration_quotient n).socle

end Field

end HasFiniteConjugacyOrbitUnder

end CharacteristicSubquotient

section Semisimplification

namespace HasFiniteConjugacyOrbitUnder

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {H : Subgroup (MulAut G)} {ρ : Representation k G V}

/-- **Semisimplification preserves finite conjugacy orbits.** -/
theorem semisimplification [FiniteDimensional k V]
    (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) :
    HasFiniteConjugacyOrbitUnder H ρ.semisimplification.asGroupHom := by
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv ρ).mp hρ
  have : Finite S := hS.to_subtype
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv ρ.semisimplification
    (fun σ : S ↦ σ.val.semisimplification) fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, ⟨e⟩⟩ := hcover φ hφ
  obtain ⟨e₁⟩ := ρ.nonempty_equiv_semisimplification_comp φ
  obtain ⟨e₂⟩ := Representation.nonempty_equiv_semisimplification_of_equiv e
  exact ⟨⟨σ, hσ⟩, ⟨e₁.trans e₂⟩⟩

private theorem nonempty_equivSeriesSemisimplificationOfEquiv
    [FiniteDimensional k V] {φ : MulAut G} {σ : Representation k G V}
    (e₀ : _root_.Representation.Equiv (ρ.comp φ.toMonoidHom) σ)
    (s : CompositionSeries (Submodule k[G] σ.asModule))
    (hs_bot : s.head = ⊥) (hs_top : s.last = ⊤) :
    Nonempty (_root_.Representation.Equiv (ρ.semisimplification.comp φ.toMonoidHom)
      (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s))) := by
  obtain ⟨e₁⟩ := ρ.nonempty_equiv_semisimplification_comp φ
  obtain ⟨e₂⟩ := _root_.Representation.nonempty_equiv_semisimplification_of_equiv e₀
  obtain ⟨e₃⟩ := TauCeti.nonempty_linearEquiv_seriesSemisimplification s hs_bot hs_top
  let e₄ : σ.semisimplification.Equiv
      (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s)) :=
    TauCeti.Representation.equivOfAsModuleLinearEquiv
      (σ.semisimplificationAsModuleEquiv ≪≫ₗ e₃.symm ≪≫ₗ
        (TauCeti.Representation.ofModule'AsModuleEquiv _).symm)
  exact ⟨(e₁.trans e₂).trans e₄⟩

private theorem nonempty_equiv_factor_of_intertwiningMap_series
    {M : Type*} [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
    (s : CompositionSeries (Submodule k[G] M))
    {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} [τ.IsIrreducible]
    (g : τ.IntertwiningMap (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s)))
    (hg : g ≠ 0) :
    ∃ i : Fin s.length, Nonempty (τ.Equiv (_root_.Representation.ofModule'
      (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)))) := by
  have hg_ne : ∃ u i, (g u) i ≠ 0 := by
    by_contra! hall
    exact hg (_root_.Representation.IntertwiningMap.ext <|
      LinearMap.ext fun u ↦ funext fun i ↦ hall u i)
  obtain ⟨u, i, hui⟩ := hg_ne
  let F : Representation k G
      (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) :=
    _root_.Representation.ofModule' _
  let proj : (_root_.Representation.ofModule'
      (TauCeti.seriesSemisimplification s)).IntertwiningMap F :=
    ⟨LinearMap.proj i, fun a ↦ LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.proj_apply,
        TauCeti.Representation.ofModule'_apply, TauCeti.Representation.ofModule'_apply]
      rfl⟩
  let h := proj.comp g
  have hh_ne : h ≠ 0 := fun h0 ↦ hui (DFunLike.congr_fun h0 u)
  have : F.IsIrreducible :=
    (TauCeti.Representation.isIrreducible_ofModule'_iff _).mpr
      (TauCeti.isSimpleModule_subquotient s i)
  have hh_bij := (_root_.Representation.IsIrreducible.bijective_or_eq_zero h).resolve_right hh_ne
  exact ⟨i, ⟨_root_.Representation.Equiv.mk
    (LinearEquiv.ofBijective h.toLinearMap hh_bij) fun a ↦ h.isIntertwining' a⟩⟩

private theorem nonempty_equiv_factor_of_series_intertwiningMap
    {M : Type*} [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
    (s : CompositionSeries (Submodule k[G] M))
    {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} [τ.IsIrreducible]
    (g : (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s)).IntertwiningMap τ)
    (hg : g ≠ 0) :
    ∃ i : Fin s.length, Nonempty (τ.Equiv (_root_.Representation.ofModule'
      (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)))) := by
  classical
  have hg_ne : ∃ x, g x ≠ 0 := by
    by_contra! hall
    exact hg (_root_.Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ hall x)
  obtain ⟨x, hx⟩ := hg_ne
  let F (i : Fin s.length) : Representation k G
      (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) :=
    _root_.Representation.ofModule' _
  let incl (i : Fin s.length) : (F i).IntertwiningMap
      (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s)) :=
    ⟨LinearMap.single k (fun j : Fin s.length ↦
        ↥(s j.succ) ⧸ Submodule.comap (s j.succ).subtype (s j.castSucc)) i,
      fun a ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply]
        rw [TauCeti.Representation.ofModule'_apply, TauCeti.Representation.ofModule'_apply]
        funext j
        by_cases hj : j = i
        · subst hj
          simp [LinearMap.single_apply]
        · simp [LinearMap.single_apply, hj]⟩
  have hex_i : ∃ i, g (incl i (x i)) ≠ 0 := by
    by_contra! hall
    apply hx
    have hsum : (∑ i, incl i (x i)) = x := by
      ext j
      simp [incl, Finset.sum_apply]
    rw [← hsum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hall i
  obtain ⟨i, hi⟩ := hex_i
  let h := g.comp (incl i)
  have hh_ne : h ≠ 0 := fun h0 ↦ hi (DFunLike.congr_fun h0 (x i))
  have : (F i).IsIrreducible :=
    (TauCeti.Representation.isIrreducible_ofModule'_iff _).mpr
      (TauCeti.isSimpleModule_subquotient s i)
  have hh_bij := (_root_.Representation.IsIrreducible.bijective_or_eq_zero h).resolve_right hh_ne
  exact ⟨i, ⟨(_root_.Representation.Equiv.mk
    (LinearEquiv.ofBijective h.toLinearMap hh_bij) fun a ↦ h.isIntertwining' a).symm⟩⟩

private theorem hasFiniteConjugacyOrbitUnder_of_semisimplification_factor
    [FiniteDimensional k V] (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom)
    {U : Type*} [AddCommGroup U] [Module k U] {τ : Representation k G U}
    (hstep : ∀ ⦃φ : MulAut G⦄ ⦃σ : Representation k G V⦄
      (_e₀ : _root_.Representation.Equiv (ρ.comp φ.toMonoidHom) σ)
      (s : CompositionSeries (Submodule k[G] σ.asModule))
      (_hs_bot : s.head = ⊥) (_hs_top : s.last = ⊤)
      (_E : _root_.Representation.Equiv (ρ.semisimplification.comp φ.toMonoidHom)
        (_root_.Representation.ofModule' (TauCeti.seriesSemisimplification s))),
      ∃ i : Fin s.length, Nonempty (_root_.Representation.Equiv (τ.comp φ.toMonoidHom)
        (_root_.Representation.ofModule'
          (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc))))) :
    HasFiniteConjugacyOrbitUnder H τ.asGroupHom := by
  classical
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv ρ).mp hρ
  have : Finite S := hS.to_subtype
  choose s hs_bot hs_top using fun σ : S ↦
    exists_compositionSeries_of_isNoetherian_isArtinian k[G] σ.val.asModule
  let ι := Σ σ : S, Fin (s σ).length
  let F (p : ι) : Representation k G (↥((s p.1) p.2.succ) ⧸
      Submodule.comap ((s p.1) p.2.succ).subtype ((s p.1) p.2.castSucc)) :=
    _root_.Representation.ofModule' _
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv τ F fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, ⟨e₀⟩⟩ := hcover φ hφ
  obtain ⟨E⟩ := nonempty_equivSeriesSemisimplificationOfEquiv e₀ (s ⟨σ, hσ⟩)
    (hs_bot ⟨σ, hσ⟩) (hs_top ⟨σ, hσ⟩)
  obtain ⟨i, ⟨ei⟩⟩ := hstep e₀ (s ⟨σ, hσ⟩) (hs_bot ⟨σ, hσ⟩) (hs_top ⟨σ, hσ⟩) E
  exact ⟨⟨⟨σ, hσ⟩, i⟩, ⟨ei⟩⟩

/-- **Every irreducible subrepresentation / constituent mapping into `ρ.semisimplification` has
finite conjugacy orbit.** -/
theorem of_intertwiningMap_semisimplification [FiniteDimensional k V]
    (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} [τ.IsIrreducible]
    (f : τ.IntertwiningMap ρ.semisimplification) (hf : f ≠ 0) :
    HasFiniteConjugacyOrbitUnder H τ.asGroupHom := by
  refine hasFiniteConjugacyOrbitUnder_of_semisimplification_factor hρ
    fun φ σ _e₀ s _hs_bot _hs_top E ↦ ?_
  let fφ : _root_.Representation.IntertwiningMap
      (τ.comp φ.toMonoidHom) (ρ.semisimplification.comp φ.toMonoidHom) :=
    ⟨f.toLinearMap, fun g ↦ f.isIntertwining' (φ g)⟩
  let g := E.toIntertwiningMap.comp fφ
  have hg : g ≠ 0 := fun hg0 ↦ hf (by
    ext u
    have h0 : E (f u) = 0 := DFunLike.congr_fun hg0 u
    exact E.injective (h0.trans (map_zero E).symm))
  have : _root_.Representation.IsIrreducible (τ.comp φ.toMonoidHom) :=
    (φ.isIrreducible_comp_equiv_iff τ).mpr inferInstance
  exact nonempty_equiv_factor_of_intertwiningMap_series s g hg

/-- **Every irreducible quotient / constituent receiving a nonzero map from `ρ.semisimplification`
has finite conjugacy orbit.** -/
theorem of_semisimplification_intertwiningMap [FiniteDimensional k V]
    (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom) {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} [τ.IsIrreducible]
    (f : ρ.semisimplification.IntertwiningMap τ) (hf : f ≠ 0) :
    HasFiniteConjugacyOrbitUnder H τ.asGroupHom := by
  refine hasFiniteConjugacyOrbitUnder_of_semisimplification_factor hρ
    fun φ σ _e₀ s _hs_bot _hs_top E ↦ ?_
  let fφ : _root_.Representation.IntertwiningMap
      (ρ.semisimplification.comp φ.toMonoidHom) (τ.comp φ.toMonoidHom) :=
    ⟨f.toLinearMap, fun g ↦ f.isIntertwining' (φ g)⟩
  let g := fφ.comp E.symm.toIntertwiningMap
  have hg : g ≠ 0 := fun hg0 ↦ hf (by
    ext v
    have h0 : f (E.symm (E v)) = 0 := DFunLike.congr_fun hg0 (E v)
    rwa [E.symm_apply_apply] at h0)
  have : _root_.Representation.IsIrreducible (τ.comp φ.toMonoidHom) :=
    (φ.isIrreducible_comp_equiv_iff τ).mpr inferInstance
  exact nonempty_equiv_factor_of_series_intertwiningMap s g hg

/-- **Every irreducible subrepresentation of a finite-dimensional semisimple representation with
finite conjugacy orbit has finite conjugacy orbit.** -/
theorem of_intertwiningMap_of_isSemisimpleRepresentation [FiniteDimensional k V]
    [ρ.IsSemisimpleRepresentation] (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom)
    {U : Type*} [AddCommGroup U] [Module k U] {τ : Representation k G U} [τ.IsIrreducible]
    (f : τ.IntertwiningMap ρ) (hf : f ≠ 0) :
    HasFiniteConjugacyOrbitUnder H τ.asGroupHom := by
  obtain ⟨e⟩ := ρ.nonempty_equiv_semisimplification_iff.mpr inferInstance
  refine of_intertwiningMap_semisimplification hρ (e.symm.toIntertwiningMap.comp f) fun h0 ↦ hf ?_
  ext u
  exact e.symm.toLinearEquiv.injective (by simpa using DFunLike.congr_fun h0 u)

/-- **Every irreducible quotient of a finite-dimensional semisimple representation with finite
conjugacy orbit has finite conjugacy orbit.** -/
theorem of_isSemisimpleRepresentation_intertwiningMap [FiniteDimensional k V]
    [ρ.IsSemisimpleRepresentation] (hρ : HasFiniteConjugacyOrbitUnder H ρ.asGroupHom)
    {U : Type*} [AddCommGroup U] [Module k U] {τ : Representation k G U} [τ.IsIrreducible]
    (f : ρ.IntertwiningMap τ) (hf : f ≠ 0) :
    HasFiniteConjugacyOrbitUnder H τ.asGroupHom := by
  obtain ⟨e⟩ := ρ.nonempty_equiv_semisimplification_iff.mpr inferInstance
  refine of_semisimplification_intertwiningMap hρ (f.comp e.toIntertwiningMap) fun h0 ↦ hf ?_
  ext v
  simpa using DFunLike.congr_fun h0 (e.symm v)

end HasFiniteConjugacyOrbitUnder

end Semisimplification

end TauCeti
