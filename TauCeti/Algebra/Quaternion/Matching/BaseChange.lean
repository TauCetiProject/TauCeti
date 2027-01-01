/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
public import TauCeti.Algebra.Quaternion.BaseChange
public import TauCeti.Algebra.Quaternion.Matching.Basic
import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.RingTheory.Flat.Centralizer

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
  [Algebra.IsCentral F ℍ[F,c₁,c₂,c₃]]

section AlgEquiv

variable {x : ℍ[F,c₁,c₂,c₃]} {M : Matrix (Fin 2) (Fin 2) F} (h : IsMatching x M)
  (hM : Irreducible M.charpoly)

/-- **Matching elliptic elements have isomorphic centralizers over every commutative `F`-algebra
`S`**, when `ℍ[F,c₁,c₂,c₃]` is central. The isomorphism is the extension of scalars of
`QuaternionAlgebra.IsMatching.centralizerAlgEquiv`. -/
noncomputable def baseChangeCentralizerAlgEquiv :
    Subalgebra.centralizer S {mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ x} ≃ₐ[S]
      Subalgebra.centralizer S {M.map (algebraMap F S)} :=
  -- by definition `(Algebra.ofId F S).mapMatrix M` is `M.map (algebraMap F S)`
  (isBaseChange_mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃).centralizerSingletonAlgEquiv
    (Algebra.isBaseChange_mapMatrix F S (Fin 2)) (h.centralizerAlgEquiv hM)

/-- On the image of the centralizer over `F`, the isomorphism over `S` is the one over `F`. -/
@[simp]
theorem coe_baseChangeCentralizerAlgEquiv_centralizerMap
    (hx : {mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ x} ⊆ mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ '' {x})
    (c : Subalgebra.centralizer F {x}) :
    (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM
      ((mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃).centralizerMap S hx c) : Matrix (Fin 2) (Fin 2) S) =
      (h.centralizerAlgEquiv hM c : Matrix (Fin 2) (Fin 2) F).map (algebraMap F S) :=
  -- as in the definition, `(Algebra.ofId F S).mapMatrix` is `Matrix.map` by `algebraMap F S`
  (congrArg Subtype.val <| (isBaseChange_mapAlgHom F S c₁ c₂ c₃ h₁ h₂
    h₃).centralizerSingletonAlgEquiv_centralizerMap (Algebra.isBaseChange_mapMatrix F S (Fin 2))
      (h.centralizerAlgEquiv hM) c).trans (AlgHom.centralizerMap_apply_coe S _ _ _)

/-- On the image of the centralizer over `F`, the inverse of the isomorphism over `S` is the one
over `F`. -/
@[simp]
theorem coe_baseChangeCentralizerAlgEquiv_symm_centralizerMap
    (hM' : {M.map (algebraMap F S)} ⊆ (Algebra.ofId F S).mapMatrix '' {M})
    (c : Subalgebra.centralizer F {M}) :
    ((h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM).symm
      ((Algebra.ofId F S).mapMatrix.centralizerMap S hM' c) : ℍ[S,d₁,d₂,d₃]) =
      mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ ((h.centralizerAlgEquiv hM).symm c) := by
  have hx : {mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ x} ⊆ mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ '' {x} := by simp
  have key : (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM).symm
      ((Algebra.ofId F S).mapMatrix.centralizerMap S hM' c) =
      (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃).centralizerMap S hx
        ((h.centralizerAlgEquiv hM).symm c) := by
    refine (AlgEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
    rw [coe_baseChangeCentralizerAlgEquiv_centralizerMap, AlgEquiv.apply_symm_apply,
      AlgHom.centralizerMap_apply_coe]
    exact congrArg (Matrix.map _) (funext (Algebra.ofId_apply S))
  rw [key, AlgHom.centralizerMap_apply_coe]

/-- The isomorphism between the centralizers over `S` is the restriction of a linear map from
`ℍ[S,c₁,c₂,c₃]` to `M₂(S)`. -/
theorem exists_linearMap_eq_baseChangeCentralizerAlgEquiv :
    ∃ L : ℍ[S,d₁,d₂,d₃] →ₗ[S] Matrix (Fin 2) (Fin 2) S,
      ∀ c, (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM c : Matrix (Fin 2) (Fin 2) S) = L c :=
  (isBaseChange_mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃).exists_linearMap_eq_centralizerSingletonAlgEquiv
    (Algebra.isBaseChange_mapMatrix F S (Fin 2)) (h.centralizerAlgEquiv hM)

/-- The inverse of the isomorphism between the centralizers over `S` is the restriction of a linear
map from `M₂(S)` to `ℍ[S,c₁,c₂,c₃]`. -/
theorem exists_linearMap_eq_baseChangeCentralizerAlgEquiv_symm :
    ∃ L : Matrix (Fin 2) (Fin 2) S →ₗ[S] ℍ[S,d₁,d₂,d₃],
      ∀ c, ((h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM).symm c : ℍ[S,d₁,d₂,d₃]) = L c := by
  have hφ := isBaseChange_mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃
  have hφ' := Algebra.isBaseChange_mapMatrix F S (Fin 2)
  have key := hφ'.exists_linearMap_eq_centralizerSingletonAlgEquiv hφ
    (h.centralizerAlgEquiv hM).symm
  rwa [← hφ.centralizerSingletonAlgEquiv_symm hφ'] at key

/-- The isomorphism between the centralizers over `S` takes each element to a matching element. -/
theorem isMatching_baseChangeCentralizerAlgEquiv
    (c : Subalgebra.centralizer S {mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ x}) :
    IsMatching (c : ℍ[S,d₁,d₂,d₃])
      (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM c : Matrix (Fin 2) (Fin 2) S) := by
  -- the traces are linear in `c`, so that it is enough to compare them over `F`
  have htr : (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM c : Matrix (Fin 2) (Fin 2) S).trace =
      reducedTrace d₁ d₂ d₃ c := by
    refine LinearMap.congr_fun (((isBaseChange_mapAlgHom F S c₁ c₂ c₃ h₁ h₂
      h₃).centralizerMap_singleton S x).algHom_ext
        (traceLinearMap (Fin 2) S S ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ
          (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM).toLinearMap)
        (reducedTrace d₁ d₂ d₃ ∘ₗ (Subalgebra.val _).toLinearMap) fun c ↦ ?_) c
    simpa using ((h.isMatching_centralizerAlgEquiv hM c).map (algebraMap F S) h₁ h₂ h₃).trace_eq
  -- the norms are the products of `c` and of its image `N` with `trd c - c` and with `tr N - N`
  refine isMatching_iff.2 ⟨htr, ?_⟩
  set E := h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hM
  have hc : c * (reducedTrace d₁ d₂ d₃ c • 1 - c) = normForm d₁ d₂ d₃ c • 1 := Subtype.ext <| by
    have hstar : reducedTrace d₁ d₂ d₃ c • (1 : ℍ[S,d₁,d₂,d₃]) - c = star (c : ℍ[S,d₁,d₂,d₃]) := by
      rw [← Algebra.algebraMap_eq_smul_one, coe_algebraMap, coe_reducedTrace, add_sub_cancel_left]
    simp [hstar, self_mul_star, ← coe_algebraMap, Algebra.algebraMap_eq_smul_one]
  have hdet : (E c : Matrix (Fin 2) (Fin 2) S).det • (1 : Matrix (Fin 2) (Fin 2) S) =
      normForm d₁ d₂ d₃ c • 1 := by
    rw [← mul_adjugate, adjugate_fin_two_eq_trace_smul_one_sub, htr]
    simpa using congrArg Subtype.val (congrArg E hc)
  simpa using congrFun₂ hdet 0 0

end AlgEquiv

section MulEquiv

variable {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
  (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
  (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly)

/-- **Matching elliptic elements have isomorphic centralizers in `ℍ[S,c₁,c₂,c₃]ˣ` and in `GL₂(S)`**,
for every commutative `F`-algebra `S`, when `ℍ[F,c₁,c₂,c₃]` is central. -/
noncomputable def baseChangeCentralizerMulEquiv :
    Subgroup.centralizer {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : _ →* ℍ[S,d₁,d₂,d₃]) u} ≃*
      Subgroup.centralizer {GeneralLinearGroup.map (algebraMap F S) g} :=
  -- by definition, the elements of the algebras underlying the two units are the images of `u`, `g`
  (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg).centralizerUnitsCongr
    (v := GeneralLinearGroup.map (algebraMap F S) g)

theorem baseChangeCentralizerMulEquiv_def :
    h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg =
      (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg).centralizerUnitsCongr
        (u := Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : _ →* ℍ[S,d₁,d₂,d₃]) u)
        (v := GeneralLinearGroup.map (algebraMap F S) g) :=
  (rfl)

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
  AlgEquiv.coe_centralizerUnitsCongr (v := GeneralLinearGroup.map (algebraMap F S) g) _ w hw

/-- The inverse isomorphism of the centralizers in the unit groups is the one of the centralizers in
the algebras. -/
theorem coe_baseChangeCentralizerMulEquiv_symm
    (w : Subgroup.centralizer {GeneralLinearGroup.map (algebraMap F S) g})
    (hw : ((w : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) ∈
      Subalgebra.centralizer S {(g : Matrix (Fin 2) (Fin 2) F).map (algebraMap F S)}) :
    (((h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg).symm w : ℍ[S,d₁,d₂,d₃]ˣ) : ℍ[S,d₁,d₂,d₃]) =
      (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg).symm ⟨(w : GL (Fin 2) S), hw⟩ :=
  AlgEquiv.coe_centralizerUnitsCongr_symm (v := GeneralLinearGroup.map (algebraMap F S) g) _ w hw

/-- The isomorphism of the centralizers in the unit groups takes each element to a matching
element. -/
theorem isMatching_baseChangeCentralizerMulEquiv
    (w : Subgroup.centralizer
      {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u}) :
    IsMatching ((w : ℍ[S,d₁,d₂,d₃]ˣ) : ℍ[S,d₁,d₂,d₃])
      ((h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg w : GL (Fin 2) S) :
        Matrix (Fin 2) (Fin 2) S) := by
  rw [h.coe_baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg w
    (Subalgebra.coe_mem_centralizer_singleton_iff.2 w.property)]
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
    Subalgebra.coe_mem_centralizer_singleton_iff.2 w.property
  refine Units.ext <| (h.coe_baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg ⟨_, hw⟩
    (Subalgebra.coe_mem_centralizer_singleton_iff.2 hw)).trans ?_
  have key := h.coe_baseChangeCentralizerAlgEquiv_centralizerMap S h₁ h₂ h₃ hg (by simp) ⟨_, hw'⟩
  rw [← h.coe_centralizerMulEquiv hg w hw'] at key
  exact (congrArg (fun c ↦ (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg c :
    Matrix (Fin 2) (Fin 2) S)) (Subtype.ext (by simp))).trans key

/-- **The inverse of the isomorphism over `S` extends the one over `F`**: on the image of an element
`w` of the centralizer of `g` in `GL₂(F)`, it is given by the inverse of
`QuaternionAlgebra.IsMatching.centralizerMulEquiv`. -/
@[simp]
theorem coe_baseChangeCentralizerMulEquiv_symm_map (w : Subgroup.centralizer {g})
    (hw : GeneralLinearGroup.map (algebraMap F S) w ∈
      Subgroup.centralizer {GeneralLinearGroup.map (algebraMap F S) g}) :
    ((h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg).symm ⟨_, hw⟩ : ℍ[S,d₁,d₂,d₃]ˣ) =
      Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃])
        ((h.centralizerMulEquiv hg).symm w) := by
  obtain ⟨v, rfl⟩ := (h.centralizerMulEquiv hg).surjective w
  have hv : Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) v ∈
      Subgroup.centralizer
        {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u} :=
    Subgroup.mem_centralizer_singleton_iff.2 <|
      (show Commute _ _ from Subgroup.mem_centralizer_singleton_iff.1 v.property).map _
  rw [(MulEquiv.symm_apply_eq _).2 (Subtype.ext
    (h.coe_baseChangeCentralizerMulEquiv_map S h₁ h₂ h₃ hg v hv)).symm, MulEquiv.symm_apply_apply]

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

/-- The inverse isomorphism takes the image of `g` to the image of `u`. -/
@[simp]
theorem coe_baseChangeCentralizerMulEquiv_symm_self
    (hg' : GeneralLinearGroup.map (algebraMap F S) g ∈
      Subgroup.centralizer {GeneralLinearGroup.map (algebraMap F S) g}) :
    ((h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg).symm ⟨_, hg'⟩ : ℍ[S,d₁,d₂,d₃]ˣ) =
      Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u := by
  have hg₀ : g ∈ Subgroup.centralizer {g} := Subgroup.mem_centralizer_singleton_iff.2 rfl
  simpa using h.coe_baseChangeCentralizerMulEquiv_symm_map S h₁ h₂ h₃ hg ⟨g, hg₀⟩ hg'

/-- The isomorphism takes each scalar `z ∈ Sˣ` to itself. It therefore descends to the quotients of
the centralizers by the centre `Sˣ`. -/
@[simp]
theorem coe_baseChangeCentralizerMulEquiv_algebraMap (z : Sˣ)
    (hz : Units.map (algebraMap S ℍ[S,d₁,d₂,d₃] : S →* ℍ[S,d₁,d₂,d₃]) z ∈ Subgroup.centralizer
      {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u}) :
    (h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg ⟨_, hz⟩ : GL (Fin 2) S) =
      GeneralLinearGroup.scalar (Fin 2) z := by
  refine Units.ext <| (h.coe_baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg ⟨_, hz⟩
    (Subalgebra.coe_mem_centralizer_singleton_iff.2 hz)).trans ?_
  have key := congrArg Subtype.val ((h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg).commutes z)
  exact (congrArg (fun c ↦ (h.baseChangeCentralizerAlgEquiv S h₁ h₂ h₃ hg c :
    Matrix (Fin 2) (Fin 2) S)) (Subtype.ext (by simp))).trans <|
      key.trans (by simp [algebraMap_eq_diagonal, Pi.algebraMap_def])

/-- The inverse isomorphism takes each scalar `z ∈ Sˣ` to itself. -/
@[simp]
theorem coe_baseChangeCentralizerMulEquiv_symm_algebraMap (z : Sˣ)
    (hz : GeneralLinearGroup.scalar (Fin 2) z ∈
      Subgroup.centralizer {GeneralLinearGroup.map (algebraMap F S) g}) :
    ((h.baseChangeCentralizerMulEquiv S h₁ h₂ h₃ hg).symm ⟨_, hz⟩ : ℍ[S,d₁,d₂,d₃]ˣ) =
      Units.map (algebraMap S ℍ[S,d₁,d₂,d₃] : S →* ℍ[S,d₁,d₂,d₃]) z := by
  have hz' : Units.map (algebraMap S ℍ[S,d₁,d₂,d₃] : S →* ℍ[S,d₁,d₂,d₃]) z ∈ Subgroup.centralizer
      {Units.map (mapAlgHom F S c₁ c₂ c₃ h₁ h₂ h₃ : ℍ[F,c₁,c₂,c₃] →* ℍ[S,d₁,d₂,d₃]) u} :=
    Subgroup.mem_centralizer_singleton_iff.2 (Units.ext (Algebra.commutes _ _))
  rw [(MulEquiv.symm_apply_eq _).2 (Subtype.ext
    (h.coe_baseChangeCentralizerMulEquiv_algebraMap S h₁ h₂ h₃ hg z hz')).symm]

end MulEquiv

end QuaternionAlgebra.IsMatching
