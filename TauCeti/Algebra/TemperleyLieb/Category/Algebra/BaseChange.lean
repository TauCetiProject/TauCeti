/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.BaseChange
public import TauCeti.Algebra.TemperleyLieb.Category.MarkovTrace

/-!
# Coefficient change of the Temperley–Lieb diagram algebras

For a ring homomorphism `φ : R →+* S` with `φ δ = δ'`, the base-change functor
`TauCeti.TLCat.mapRingHom` induces the coefficient change `TauCeti.TLAlg.mapRingHom` of diagram
algebras, applying `φ` to every coefficient in the diagram basis. It is functorial in `φ`, fixes
the generators, commutes with vertical reflection and with the tower inclusion, and it corresponds
to the coefficient change `TauCeti.TemperleyLieb.mapRingHom` of the presented algebras under the
comparison map `TauCeti.TemperleyLieb.toTLAlg` (`TauCeti.TemperleyLieb.toTLAlg_mapRingHom`). It
carries the diagrammatic trace at `δ` to its image under `φ` (`TauCeti.TLAlg.trace_mapRingHom`).

## Main definitions

* `TauCeti.TLAlg.mapRingHom`: coefficient change of diagram algebras along `φ : R →+* S`.

## Main results

* `TauCeti.TLAlg.mapRingHom_id`, `TauCeti.TLAlg.mapRingHom_mapRingHom`: functoriality in `φ`.
* `TauCeti.TLAlg.mapRingHom_star`, `TauCeti.TLAlg.mapRingHom_incl`: coefficient change commutes
  with vertical reflection and with the tower inclusion.
* `TauCeti.TemperleyLieb.toTLAlg_mapRingHom`: the comparison map intertwines the coefficient
  changes on the two sides.
* `TauCeti.TLAlg.trace_mapRingHom`: coefficient change applies `φ` to the diagrammatic trace.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

namespace TLAlg

variable {R : Type u} [CommRing R] {δ : R} {S : Type v} [CommRing S] {δ' : S}

/-- **Coefficient change** of diagram algebras along a ring homomorphism `φ : R →+* S` with
`φ δ = δ'`: the ring homomorphism `TLAlg R δ n →+* TLAlg S δ' n` applying `φ` to every coefficient
in the diagram basis, induced by the base-change functor `TauCeti.TLCat.mapRingHom`. -/
noncomputable def mapRingHom (φ : R →+* S) (hδ : φ δ = δ') (n : ℕ) :
    TLAlg R δ n →+* TLAlg S δ' n :=
  (TLCat.mapRingHom φ hδ).mapEndRingHom (TLCat.of n)

@[simp]
theorem asHom_mapRingHom (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (x : TLAlg R δ n) :
    (mapRingHom φ hδ n x).asHom = (TLCat.mapRingHom φ hδ).map x.asHom :=
  Functor.mapEndRingHom_apply_asHom _ _ x

/-- Coefficient change along the identity is the identity. -/
@[simp]
theorem mapRingHom_id (hδ : RingHom.id R δ = δ) {n : ℕ} (x : TLAlg R δ n) :
    mapRingHom (RingHom.id R) hδ n x = x :=
  End.ext <| (asHom_mapRingHom _ hδ x).trans <| by
    have h := TLCat.mapRingHomIdIso.hom.naturality x.asHom
    rw [TLCat.mapRingHomIdIso_hom_app, Functor.id_map] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

/-- Successive coefficient changes are the coefficient change along the composite. -/
@[simp]
theorem mapRingHom_mapRingHom {T : Type w} [CommRing T] {δ'' : T} (φ : R →+* S) (hδ : φ δ = δ')
    (ψ : S →+* T) (hδ' : ψ δ' = δ'') {n : ℕ} (x : TLAlg R δ n) :
    mapRingHom ψ hδ' n (mapRingHom φ hδ n x) =
      mapRingHom (ψ.comp φ) (by rw [RingHom.comp_apply, hδ, hδ']) n x :=
  End.ext <| by
    rw [asHom_mapRingHom, asHom_mapRingHom, asHom_mapRingHom]
    have h := (TLCat.mapRingHomCompIso φ hδ ψ hδ').hom.naturality x.asHom
    rw [TLCat.mapRingHomCompIso_hom_app, Functor.comp_map] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

/-- Coefficient change sends each basis diagram to the same basis diagram. -/
@[simp]
theorem mapRingHom_of_diagBasis (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ}
    (x : PlanarMatching (n + n)) :
    mapRingHom φ hδ n (End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x)) =
      End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x) :=
  End.ext <| (asHom_mapRingHom φ hδ _).trans
    (TLCat.mapRingHom_map_diagBasis φ hδ (X := TLCat.of n) (Y := TLCat.of n) x)

/-- Coefficient change is `φ`-semilinear. -/
theorem mapRingHom_smul (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (r : R) (x : TLAlg R δ n) :
    mapRingHom φ hδ n (r • x) = φ r • mapRingHom φ hδ n x :=
  End.ext <| by
    rw [asHom_mapRingHom, End.smul_asHom, End.smul_asHom, asHom_mapRingHom,
      TLCat.mapRingHom_map_smul]

/-- Coefficient change fixes every generator. -/
@[simp]
theorem mapRingHom_e (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (i : Fin (n - 1)) :
    mapRingHom φ hδ n (e R δ i) = e S δ' i :=
  End.ext <| by rw [asHom_mapRingHom, asHom_e, asHom_e, TLCat.mapRingHom_map_linearize_map]

/-- Coefficient change commutes with vertical reflection. -/
@[simp]
theorem mapRingHom_star (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (x : TLAlg R δ n) :
    mapRingHom φ hδ n (star x) = star (mapRingHom φ hδ n x) :=
  End.ext <| by
    rw [asHom_mapRingHom, End.star_asHom, End.star_asHom, asHom_mapRingHom, Functor.map_dagger]

/-- Coefficient change commutes with the tower inclusion. -/
@[simp]
theorem mapRingHom_incl (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (x : TLAlg R δ n) :
    mapRingHom φ hδ (n + 1) (incl R δ n x) = incl S δ' n (mapRingHom φ hδ n x) :=
  End.ext <| by
    rw [asHom_mapRingHom, asHom_incl, asHom_incl, asHom_mapRingHom,
      TLCat.mapRingHom_map_whiskerRight]
    rfl

end TLAlg

namespace TemperleyLieb

variable {R : Type u} [CommRing R] {δ : R} {S : Type v} [CommRing S] {δ' : S}

/-- The comparison map intertwines the coefficient changes of the presented and of the diagram
algebras. -/
@[simp]
theorem toTLAlg_mapRingHom (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (x : TemperleyLieb R δ n) :
    toTLAlg S δ' n (mapRingHom n φ hδ x) = TLAlg.mapRingHom φ hδ n (toTLAlg R δ n x) := by
  have h : (toTLAlg S δ' n : TemperleyLieb S δ' n →+* TLAlg S δ' n).comp (mapRingHom n φ hδ) =
      (TLAlg.mapRingHom φ hδ n).comp (toTLAlg R δ n : TemperleyLieb R δ n →+* TLAlg R δ n) :=
    ringHom_ext (fun r ↦ by simp [Algebra.algebraMap_eq_smul_one, TLAlg.mapRingHom_smul])
      fun i ↦ by simp
  exact RingHom.congr_fun h x

end TemperleyLieb

namespace TLAlg

variable {R : Type u} [CommRing R] {δ : R} {S : Type v} [CommRing S] {δ' : S}

/-- **Coefficient change maps the diagrammatic trace to its image under `φ`**: a diagram whose
closure has `c` circles has trace `δ ^ c`, and `φ (δ ^ c) = δ' ^ c`. -/
@[simp]
theorem trace_mapRingHom (φ : R →+* S) (hδ : φ δ = δ') :
    ∀ {n : ℕ} (x : TLAlg R δ n), trace S δ' n (mapRingHom φ hδ n x) = φ (trace R δ n x)
  | 0, x | 1, x => by
    -- On at most one strand every element is a scalar.
    obtain ⟨a, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ _ x
    rw [TemperleyLieb.eq_algebraMap_aug_of_le_one (by decide) a, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, mapRingHom_smul, map_one]
    simp [hδ]
  | n + 2, x => by
    -- By the tower normal form, it suffices to treat included elements and products around the
    -- last generator, which reduce to `n + 1` strands.
    obtain ⟨a, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ (n + 2) x
    have ha := (TemperleyLieb.span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top
      (R := R) (δ := δ) n).ge (Submodule.mem_top (x := a))
    induction ha using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨b, rfl⟩ | ⟨⟨b, c⟩, rfl⟩
      · simp [trace_mapRingHom φ hδ, hδ]
      · simp only [map_mul, TemperleyLieb.toTLAlg_strandIncl, TemperleyLieb.toTLAlg_e,
          mapRingHom_incl, mapRingHom_e]
        rw [← trace_condExp (x := incl S δ' _ _ * _ * _), condExp_incl_mul_e_last_mul_incl,
          ← trace_condExp (x := incl R δ _ _ * _ * _), condExp_incl_mul_e_last_mul_incl,
          ← map_mul, trace_mapRingHom φ hδ]
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul r a _ ha => simp only [map_smul, mapRingHom_smul, smul_eq_mul, map_mul, ha]

end TLAlg

end TauCeti
