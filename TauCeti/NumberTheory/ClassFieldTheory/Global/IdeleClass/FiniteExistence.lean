/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Existence
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteOpenSubgroup

/-!
# Characters of the finite ideles with open kernel factor through the Artin map

For a number field `K` and a homomorphism `θ` from the finite ideles `𝔸_{K,f}^×` to a group `C`
with open kernel and trivial on `K^×`, there is a homomorphism `μ : G_K^ab → C` with open kernel
such that `μ (Art_K x) = θ x` for every finite idele `x`
(`TauCeti.ClassFieldTheory.exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker`). This is the
existence theorem in character form, for characters with open kernel.

The proof pushes `θ` to the idele class group `C_K` through the finite components. The kernel
of this lift is open and, as it contains the totally positive principal ideles, of finite index,
so by global existence (`globalAbelianExistence`) it is the norm group of a finite abelian
extension `L/K`. The global Artin map of `L/K` identifies `C_K` modulo that norm group with
`Gal(L/K)^ab`, and `μ` is inversion (the geometric normalisation of `Art_K`), then restriction
`G_K^ab → Gal(L/K)^ab`, then the character this identification induces.

## Provenance

The statement follows `New.exists_comp_artinMap` in
`src/Lib/ClassField/Global/ExistenceTheorem.lean` of [lsernau/grh-lean][grh] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), restricted to characters with open kernel and
without its hypothesis that `K` is totally complex, which only the general case needs. The proof
here is new, on Tau Ceti's global class formation.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Global/ExistenceTheorem.lean
-/

public noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {C : Type*} [Group C]

/-- A homomorphism `θ` of the finite ideles trivial on `K^×`, read on the idele class group
`C_K` through the finite components. -/
private def ideleClassLift (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C)
    (hθ : ∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1) :
    IdeleClassGroup (𝓞 K) K →* C :=
  QuotientGroup.lift _ (θ.comp (IdeleGroup.toFiniteIdele (𝓞 K) K)) <| by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, IdeleGroup.toFiniteIdele_unitEmbedding, hθ]

private theorem ideleClassLift_mk (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C)
    (hθ : ∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1) (a : IdeleGroup (𝓞 K) K) :
    ideleClassLift θ hθ a = θ (IdeleGroup.toFiniteIdele (𝓞 K) K a) :=
  QuotientGroup.lift_mk _ _ _

/-- The lift of `θ` to `C_K` has the same values as `θ`. -/
private theorem range_ideleClassLift (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C)
    (hθ : ∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1) :
    (ideleClassLift θ hθ).range = θ.range := by
  ext c
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨_, (ideleClassLift_mk θ hθ a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨IdeleGroup.ofFiniteIdele (𝓞 K) K a, by
      rw [ideleClassLift_mk, IdeleGroup.toFiniteIdele_ofFiniteIdele]⟩

/-- If `θ` has open kernel, so does its lift to `C_K`. -/
private theorem isOpen_ker_ideleClassLift {θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C}
    (hθ : ∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1)
    (hker : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    IsOpen ((ideleClassLift θ hθ).ker : Set (IdeleClassGroup (𝓞 K) K)) := by
  -- The preimage of the kernel in the ideles is the preimage of `ker θ` in the finite ideles.
  have h : (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) ⁻¹'
      ((ideleClassLift θ hθ).ker : Set (IdeleClassGroup (𝓞 K) K)) =
        IdeleGroup.toFiniteIdele (𝓞 K) K ⁻¹' (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    ext a
    simp only [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, ideleClassLift_mk]
  rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage, h]
  exact hker.preimage (IdeleGroup.continuous_toFiniteIdele (𝓞 K) K)

/-- If `θ` has open kernel, its lift to `C_K` has kernel of finite index. -/
private theorem finiteIndex_ker_ideleClassLift {θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C}
    (hθ : ∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1)
    (hker : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    (ideleClassLift θ hθ).ker.FiniteIndex := by
  -- The kernel of `θ` contains the principal ideles, so it has finite index.
  have : θ.ker.FiniteIndex :=
    finiteIndex_of_isOpen_of_totallyPositiveUnits_le hker fun x _ ↦ hθ x
  refine ⟨?_⟩
  rw [Subgroup.index_ker, range_ideleClassLift, ← Subgroup.index_ker]
  exact Subgroup.FiniteIndex.index_ne_zero

/-- **The existence theorem for characters with open kernel.** A homomorphism `θ` from the finite
ideles of a number field `K` to a group, with open kernel and trivial on `K^×`, factors through
the global Artin map `Art_K : 𝔸_{K,f}^× → G_K^ab`: there is a homomorphism `μ` on `G_K^ab` with
open kernel and `μ ∘ Art_K = θ`. -/
theorem exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C)
    (hθ : ∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1)
    (hker : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    ∃ μ : Field.absoluteGaloisGroupAbelianization K →* C,
      IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization K)) ∧
        μ.comp (finiteIdeleArtinMap K) = θ := by
  set θ' := ideleClassLift θ hθ
  have := finiteIndex_ker_ideleClassLift hθ hker
  -- The kernel of `θ'` is the norm group of the class field `L` of some layer `V`.
  obtain ⟨V, -, hV⟩ := globalAbelianExistence (isOpen_ker_ideleClassLift hθ hker)
  set L := classField K V
  -- The restricted Artin map `φ : C_K → Gal(L/K)^ab` is onto, with kernel the norm group.
  let φ := (decompositionRestrict K K L).comp (absoluteGlobalArtinMap K)
  have hφ_apply (c : IdeleClassGroup (𝓞 K) K) :
      φ c = (globalArtinMap K L IsSepClosed.lift (.ofMul c)).toMul :=
    decompositionRestrict_absoluteGlobalArtinMap_apply K L c
  have hφ : Function.Surjective φ := fun q ↦ by
    obtain ⟨c, hc⟩ := surjective_globalArtinMap K L IsSepClosed.lift (.ofMul q)
    exact ⟨c.toMul, by rw [hφ_apply, ofMul_toMul, hc, toMul_ofMul]⟩
  have hφker : φ.ker = θ'.ker := by
    ext c
    rw [MonoidHom.mem_ker, hφ_apply, toMul_eq_one, globalArtinMap_eq_zero_iff,
      ← globalNormSubgroup_eq_range_classField, hV]
  -- `μ` restricts the inverse to `Gal(L/K)^ab` and applies the character induced by `θ'`.
  let θ'' := φ.liftOfSurjective hφ ⟨θ', hφker.le⟩
  let r := (decompositionRestrict K K L).comp
    (invMonoidHom : Field.absoluteGaloisGroupAbelianization K →* _)
  refine ⟨θ''.comp r, Subgroup.isOpen_mono (fun g hg ↦ ?_) (isOpen_ker_decompositionRestrict
    (K := K) (F := K) (L := L)), MonoidHom.ext fun x ↦ ?_⟩
  · rw [MonoidHom.mem_ker] at hg ⊢
    simp [r, hg]
  · have hr : r (finiteIdeleArtinMap K x) = φ (IdeleGroup.ofFiniteIdele (𝓞 K) K x) := by
      simp only [r, φ, MonoidHom.comp_apply, invMonoidHom_apply, finiteIdeleArtinMap_apply,
        inv_inv]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hr, MonoidHom.liftOfRightInverse_comp_apply]
    rw [ideleClassLift_mk, IdeleGroup.toFiniteIdele_ofFiniteIdele]

end TauCeti.ClassFieldTheory
