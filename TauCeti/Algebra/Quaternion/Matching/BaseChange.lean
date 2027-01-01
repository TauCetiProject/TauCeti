/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
public import TauCeti.Algebra.Quaternion.BaseChange
public import TauCeti.Algebra.Quaternion.Matching.Basic
import TauCeti.Algebra.Group.Subgroup.Centralizer
import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.RingTheory.Flat.IsBaseChange

/-!
# Centralizers of matching elements after extension of scalars

Let `D = ℍ[F,c₁,c₂,c₃]` be a central quaternion algebra over a field `F`, and let `u ∈ Dˣ` match an
elliptic element `g ∈ GL₂(F)`. The centralizers of `u` in `Dˣ` and of `g` in `GL₂(F)` are
isomorphic, by `QuaternionAlgebra.IsMatching.centralizerMulEquiv`. This file extends the isomorphism
to the points over an arbitrary commutative `F`-algebra `S`: the centralizer of `u` in
`ℍ[S,c₁,c₂,c₃]ˣ` is isomorphic to the centralizer of `g` in `GL₂(S)`. Both are copies of the group
of units of `S ⊗[F] F[X]/(charpoly g)`.

For a number field `F` with adele ring `S`, these are the adelic points of the two tori. The global
orbital integrals at `u` and at `g` are integrals over the quotients by them, and the isomorphism
takes the rational points of one torus to those of the other.

## Main definitions

* `QuaternionAlgebra.IsMatching.baseChangeCentralizerAlgEquiv`: the isomorphism between the
  centralizers in `ℍ[S,c₁,c₂,c₃]` and in `M₂(S)`.
* `QuaternionAlgebra.IsMatching.baseChangeCentralizerMulEquiv`: the isomorphism between the
  centralizers in the unit groups.

## Main results

* `QuaternionAlgebra.IsMatching.isMatching_baseChangeCentralizerMulEquiv`: the isomorphism takes
  each element to a matching element.
* `QuaternionAlgebra.IsMatching.coe_baseChangeCentralizerMulEquiv_map`: it extends the isomorphism
  between the centralizers over `F`.
* `QuaternionAlgebra.IsMatching.coe_baseChangeCentralizerMulEquiv_algebraMap`: it is the identity on
  the centre `Sˣ`.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
-/

public section

open Matrix Polynomial TauCeti TauCeti.QuaternionAlgebra
open scoped Quaternion

namespace QuaternionAlgebra.IsMatching

variable {F : Type*} [Field F] {c₁ c₂ c₃ : F} (S : Type*) [CommRing S] [Algebra F S] {d₁ d₂ d₃ : S}
  (h₁ : algebraMap F S c₁ = d₁) (h₂ : algebraMap F S c₂ = d₂) (h₃ : algebraMap F S c₃ = d₃)

private theorem isBaseChange_mapMatrix :
    IsBaseChange S ((Algebra.ofId F S).mapMatrix :
      Matrix (Fin 2) (Fin 2) F →ₐ[F] Matrix (Fin 2) (Fin 2) S).toLinearMap :=
  .of_equiv (TauCeti.Algebra.matrixBaseChangeAlgEquiv F S (Fin 2)).toLinearEquiv fun M ↦ by
    simpa using congrArg M.map (funext fun r ↦ (Algebra.ofId_apply S r).symm)

variable [Algebra.IsCentral F ℍ[F,c₁,c₂,c₃]]

section AlgEquiv

variable {x : ℍ[F,c₁,c₂,c₃]} {M : Matrix (Fin 2) (Fin 2) F} (h : IsMatching x M)
  (hM : Irreducible M.charpoly)

/-- **Matching elliptic elements have isomorphic centralizers over every `F`-algebra `S`.** The
isomorphism is the extension of scalars of `QuaternionAlgebra.IsMatching.centralizerAlgEquiv`. -/
noncomputable def baseChangeCentralizerAlgEquiv :
    Subalgebra.centralizer S {mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ x} ≃ₐ[S]
      Subalgebra.centralizer S {M.map (algebraMap F S)} :=
  -- by definition `(Algebra.ofId F S).mapMatrix M` is `M.map (algebraMap F S)`
  (isBaseChange_mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃).centralizerSingletonAlgEquiv
    (isBaseChange_mapMatrix S) (h.centralizerAlgEquiv hM)

/-- On the image of the centralizer over `F`, the isomorphism over `S` is the one over `F`. -/
@[simp]
theorem coe_baseChangeCentralizerAlgEquiv_centralizerSingletonMap
    (c : Subalgebra.centralizer F {x}) :
    (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM
      ((mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃).centralizerSingletonMap S x c) :
        Matrix (Fin 2) (Fin 2) S) =
      (h.centralizerAlgEquiv hM c : Matrix (Fin 2) (Fin 2) F).map (algebraMap F S) :=
  (congrArg Subtype.val <| (isBaseChange_mapAlgHom F S c₁ c₂ c₃ h₁ h₂
    h₃).centralizerSingletonAlgEquiv_centralizerSingletonMap (isBaseChange_mapMatrix S)
      (h.centralizerAlgEquiv hM) c).trans (AlgHom.coe_centralizerSingletonMap S _ M _)

/-- The isomorphism between the centralizers over `S` is the restriction of a linear map from
`ℍ[S,c₁,c₂,c₃]` to `M₂(S)`. -/
theorem exists_linearMap_eq_baseChangeCentralizerAlgEquiv :
    ∃ L : ℍ[S,d₁,d₂,d₃] →ₗ[S] Matrix (Fin 2) (Fin 2) S,
      ∀ c, (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM c : Matrix (Fin 2) (Fin 2) S) = L c := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := (Subalgebra.centralizer F {x}).toSubmodule)
    ((Subalgebra.centralizer F {M}).val.toLinearMap ∘ₗ (h.centralizerAlgEquiv hM).toLinearMap)
  have hL' (c : Subalgebra.centralizer F {x}) : L c = h.centralizerAlgEquiv hM c :=
    LinearMap.congr_fun hL c
  exact ⟨_, (isBaseChange_mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃).coe_centralizerSingletonAlgEquiv_apply
    (isBaseChange_mapMatrix S) (h.centralizerAlgEquiv hM) L hL'⟩

/-- The inverse of the isomorphism between the centralizers over `S` is the restriction of a linear
map from `M₂(S)` to `ℍ[S,c₁,c₂,c₃]`. -/
theorem exists_linearMap_eq_baseChangeCentralizerAlgEquiv_symm :
    ∃ L : Matrix (Fin 2) (Fin 2) S →ₗ[S] ℍ[S,d₁,d₂,d₃],
      ∀ c, ((h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM).symm c : ℍ[S,d₁,d₂,d₃]) = L c := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := (Subalgebra.centralizer F {M}).toSubmodule)
    ((Subalgebra.centralizer F {x}).val.toLinearMap ∘ₗ
      (h.centralizerAlgEquiv hM).symm.toLinearMap)
  have hL' (c : Subalgebra.centralizer F {M}) : L c = (h.centralizerAlgEquiv hM).symm c :=
    LinearMap.congr_fun hL c
  have hφ := isBaseChange_mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃
  have hφ' := isBaseChange_mapMatrix (F := F) S
  refine ⟨hφ'.lift ((mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃).toLinearMap ∘ₗ L), fun c ↦ ?_⟩
  have key := hφ'.coe_centralizerSingletonAlgEquiv_apply hφ (h.centralizerAlgEquiv hM).symm L hL' c
  rw [← hφ.centralizerSingletonAlgEquiv_symm hφ'] at key
  exact key

/-- The isomorphism between the centralizers over `S` takes each element to a matching element. -/
theorem isMatching_baseChangeCentralizerAlgEquiv
    (c : Subalgebra.centralizer S {mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ x}) :
    IsMatching (c : ℍ[S,d₁,d₂,d₃])
      (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM c : Matrix (Fin 2) (Fin 2) S) := by
  -- the traces are linear in `c`, so that it is enough to compare them over `F`
  have htr : (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM c : Matrix (Fin 2) (Fin 2) S).trace =
      reducedTrace d₁ d₂ d₃ c := by
    refine LinearMap.congr_fun (((isBaseChange_mapAlgHom F S c₁ c₂ c₃ h₁ h₂
      h₃).centralizerSingletonMap S x).algHom_ext
        (traceLinearMap (Fin 2) S S ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ
          (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM).toLinearMap)
        (reducedTrace d₁ d₂ d₃ ∘ₗ (Subalgebra.val _).toLinearMap) fun c ↦ ?_) c
    simpa using ((h.isMatching_centralizerAlgEquiv hM c).map (algebraMap F S) h₁ h₂ h₃).trace_eq
  -- the image `N` of `c` is a root of the reduced characteristic polynomial of `c`
  refine isMatching_iff.2 ⟨htr, ?_⟩
  nontriviality S
  set E := h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM
  have hc : c * c - reducedTrace d₁ d₂ d₃ c • c + normForm d₁ d₂ d₃ c • 1 = 0 := Subtype.ext <| by
    simpa [reducedCharpoly_def, sq, Algebra.smul_def] using
      aeval_reducedCharpoly (c : ℍ[S,d₁,d₂,d₃])
  have hN := congrArg Subtype.val (congrArg E hc)
  have hN' := (E c : Matrix (Fin 2) (Fin 2) S).aeval_self_charpoly
  rw [charpoly_fin_two, htr] at hN'
  have h₀ : (E c : Matrix (Fin 2) (Fin 2) S).det • (1 : Matrix (Fin 2) (Fin 2) S) =
      normForm d₁ d₂ d₃ c • 1 := by
    simp only [map_add, map_sub, map_mul, map_smul, map_one, map_zero, sq, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_one_mul] at hN hN'
    exact add_left_cancel (hN'.trans hN.symm)
  simpa using congrFun (congrFun h₀ 0) 0

end AlgEquiv

section MulEquiv

variable {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
  (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
  (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly)

/-- **Matching elliptic elements have isomorphic centralizers in `ℍ[S,c₁,c₂,c₃]ˣ` and in `GL₂(S)`**,
for every commutative `F`-algebra `S`. -/
noncomputable def baseChangeCentralizerMulEquiv :
    Subgroup.centralizer {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : _ →* ℍ[S,d₁,d₂,d₃]) u} ≃*
      Subgroup.centralizer {GeneralLinearGroup.map (algebraMap F S) g} :=
  -- by definition, the elements of the algebras underlying the two units are the images of `u`, `g`
  (Subalgebra.unitsCentralizerSingletonEquiv S _).trans <|
    (Units.mapEquiv (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg).toMulEquiv).trans
      (Subalgebra.unitsCentralizerSingletonEquiv S (GeneralLinearGroup.map (algebraMap F S) g)).symm

/-- The isomorphism of the centralizers in the unit groups is the one of the centralizers in the
algebras. -/
theorem coe_baseChangeCentralizerMulEquiv
    (w : Subgroup.centralizer
      {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u})
    (hw : ((w : ℍ[S,d₁,d₂,d₃]ˣ) : ℍ[S,d₁,d₂,d₃]) ∈
      Subalgebra.centralizer S {mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ (u : ℍ[F,c₁,c₂,c₃])}) :
    ((h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg w : GL (Fin 2) S) :
        Matrix (Fin 2) (Fin 2) S) =
      h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg ⟨(w : ℍ[S,d₁,d₂,d₃]ˣ), hw⟩ :=
  (Subalgebra.coe_unitsCentralizerSingletonEquiv_symm_apply S _ _).trans <|
    congrArg (fun c ↦ (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg c : Matrix (Fin 2) (Fin 2) S))
      (Subtype.ext (Subalgebra.coe_unitsCentralizerSingletonEquiv_apply S _ w))

/-- The inverse isomorphism of the centralizers in the unit groups is the one of the centralizers in
the algebras. -/
theorem coe_baseChangeCentralizerMulEquiv_symm
    (w : Subgroup.centralizer {GeneralLinearGroup.map (algebraMap F S) g})
    (hw : ((w : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) ∈
      Subalgebra.centralizer S {(g : Matrix (Fin 2) (Fin 2) F).map (algebraMap F S)}) :
    (((h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg).symm w : ℍ[S,d₁,d₂,d₃]ˣ) : ℍ[S,d₁,d₂,d₃]) =
      (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg).symm ⟨(w : GL (Fin 2) S), hw⟩ :=
  (Subalgebra.coe_unitsCentralizerSingletonEquiv_symm_apply S _ _).trans <|
    congrArg (fun c ↦ ((h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg).symm c : ℍ[S,d₁,d₂,d₃]))
      (Subtype.ext (Subalgebra.coe_unitsCentralizerSingletonEquiv_apply S
        (GeneralLinearGroup.map (algebraMap F S) g) w))

/-- The isomorphism of the centralizers in the unit groups takes each element to a matching
element. -/
theorem isMatching_baseChangeCentralizerMulEquiv
    (w : Subgroup.centralizer
      {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u}) :
    IsMatching ((w : ℍ[S,d₁,d₂,d₃]ˣ) : ℍ[S,d₁,d₂,d₃])
      ((h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg w : GL (Fin 2) S) :
        Matrix (Fin 2) (Fin 2) S) := by
  rw [h.coe_baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg w <|
    Subalgebra.mem_centralizer_singleton_iff.2
      (mem_centralizer_singleton_iff_commute_val.1 w.property)]
  exact h.isMatching_baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg ⟨(w : ℍ[S,d₁,d₂,d₃]ˣ), _⟩

/-- **The isomorphism over `S` extends the one over `F`**: on the image of an element `w` of the
centralizer of `u` in `ℍ[F,c₁,c₂,c₃]ˣ`, it is given by
`QuaternionAlgebra.IsMatching.centralizerMulEquiv`. -/
@[simp]
theorem coe_baseChangeCentralizerMulEquiv_map (w : Subgroup.centralizer {u})
    (hw : Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) w ∈
      Subgroup.centralizer
        {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u}) :
    (h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg ⟨_, hw⟩ : GL (Fin 2) S) =
      GeneralLinearGroup.map (algebraMap F S) (h.centralizerMulEquiv hg w) := by
  have hw' : ((w : ℍ[F,c₁,c₂,c₃]ˣ) : ℍ[F,c₁,c₂,c₃]) ∈
      Subalgebra.centralizer F {(u : ℍ[F,c₁,c₂,c₃])} :=
    Subalgebra.mem_centralizer_singleton_iff.2
      (mem_centralizer_singleton_iff_commute_val.1 w.property)
  refine Units.ext <| (h.coe_baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg ⟨_, hw⟩ <|
    Subalgebra.mem_centralizer_singleton_iff.2
      (mem_centralizer_singleton_iff_commute_val.1 hw)).trans ?_
  have key := h.coe_baseChangeCentralizerAlgEquiv_centralizerSingletonMap S h₁ h₂ h₃ hg ⟨_, hw'⟩
  rw [← h.coe_centralizerMulEquiv hg w hw'] at key
  exact (congrArg (fun c ↦ (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg c :
    Matrix (Fin 2) (Fin 2) S)) (Subtype.ext (by simp))).trans key

/-- The isomorphism takes the image of `u` to the image of `g`. -/
@[simp]
theorem coe_baseChangeCentralizerMulEquiv_self
    (hu : Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u ∈
      Subgroup.centralizer
        {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u}) :
    (h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg ⟨_, hu⟩ : GL (Fin 2) S) =
      GeneralLinearGroup.map (algebraMap F S) g := by
  have hu' : u ∈ Subgroup.centralizer {u} := Subgroup.mem_centralizer_singleton_iff.2 rfl
  simpa using h.coe_baseChangeCentralizerMulEquiv_map S h₁ h₂ h₃ hg ⟨u, hu'⟩ hu

/-- The isomorphism takes each scalar `z ∈ Sˣ` to itself. It therefore descends to the quotients of
the centralizers by the centre `Sˣ`. -/
@[simp]
theorem coe_baseChangeCentralizerMulEquiv_algebraMap (z : Sˣ)
    (hz : Units.map (algebraMap S ℍ[S,d₁,d₂,d₃] : S →* ℍ[S,d₁,d₂,d₃]) z ∈ Subgroup.centralizer
      {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u}) :
    (h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg ⟨_, hz⟩ : GL (Fin 2) S) =
      GeneralLinearGroup.scalar (Fin 2) z :=
  Units.ext <| (h.coe_baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg ⟨_, hz⟩ <|
    Subalgebra.mem_centralizer_singleton_iff.2
      (mem_centralizer_singleton_iff_commute_val.1 hz)).trans <|
        (congrArg Subtype.val ((h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg).commutes z)).trans
          (by simp [algebraMap_eq_diagonal, Pi.algebraMap_def])

end MulEquiv

end QuaternionAlgebra.IsMatching
