/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.RelevantPair.Stabilizer

/-!
# Scalar extension for orthogonal relevant pairs

Extension of scalars to a field extension `L / K` preserves orthogonal complements of
subspaces, orthogonal relevant pairs, framed orthogonal relevant pairs, and the stabilizer
embedding `SO(Q_W) →* SO(Q_V)`.

## Main definitions

* `QuadraticMap.Isometry.baseChangeComplementEquiv`: extend a complement framing along a field
  extension `L / K` for any quadratic isometry `f : Q_W →qᵢ Q_V`.
* `TauCeti.OrthogonalRelevantPair.baseChange`,
  `TauCeti.FramedOrthogonalRelevantPair.baseChange`: scalar extension of relevant pairs.

## Main results

* `TauCeti.OrthogonalRelevantPair.baseChange_orthogonal`: scalar extension commutes with
  `P.orthogonal`.
* `TauCeti.OrthogonalRelevantPair.specialOrthogonalGroupBaseChange_stabilizerHom`: `stabilizerHom`
  commutes with `TauCeti.QuadraticMap.specialOrthogonalGroupBaseChange`.
* `QuadraticMap.Isometry.baseChangeComplementEquiv_symm_apply_smul`,
  `TauCeti.FramedOrthogonalRelevantPair.baseChange_complementEquiv_symm_apply_smul`: the
  base-changed inverse framing sends scaled coordinate tuples to pure tensors.
* `TauCeti.FramedOrthogonalRelevantPair.baseChange_lineVector`: the distinguished line vector of
  the scalar-extended frame is `1 ⊗ₜ F.lineVector`.
* `TauCeti.FramedOrthogonalRelevantPair.baseChange_hyperbolicMap_apply`: the hyperbolic embedding
  of the scalar-extended frame sends scaled coordinate tuples to pure tensors.
-/

public section

open Module QuadraticMap QuadraticForm TauCeti.QuadraticMap

open scoped TensorProduct

namespace TauCeti

/-! ### Scalar extension of relevant pairs -/

section BaseChange

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {W V : Type*} [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V]
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V} {j : ℕ}

/-- Extend a complement framing `(range f)^⊥ ≃qᵢ H^j ⊥ ⟨c⟩` along a field extension `L / K`. -/
noncomputable def _root_.QuadraticMap.Isometry.baseChangeComplementEquiv
    (f : Q_W →qᵢ Q_V) (L : Type*) [Field L] [Algebra K L] (c : Kˣ)
    (e : (Q_V.restrict
        (LinearMap.BilinForm.orthogonal Q_V.polarBilin
          (LinearMap.range f.toLinearMap))).IsometryEquiv
      ((hyperbolicSum K j).prod ((c : K) • QuadraticMap.sq))) :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    ((Q_V.baseChange L).restrict
        (LinearMap.BilinForm.orthogonal (Q_V.baseChange L).polarBilin
          (LinearMap.range (f.baseChange L).toLinearMap))).IsometryEquiv
      ((hyperbolicSum L j).prod
        (((Units.map (algebraMap K L : K →* L) c : Lˣ) : L) • QuadraticMap.sq)) :=
  letI : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  (f.orthogonalRangeBaseChangeEquiv L).symm.trans
    ((e.baseChangeProd L).trans
      ((baseChangeHyperbolicSum (R := K) j L).prod
        ((baseChangeLine (c : K) L).trans
          (IsometryEquiv.ofEq
            (congrArg (· • (QuadraticMap.sq : QuadraticForm L L))
              (Units.coe_map (algebraMap K L : K →* L) c).symm)))))

/-- The inverse of the base-changed complement framing maps scaled coordinate tuples to pure
tensors. -/
@[simp]
theorem _root_.QuadraticMap.Isometry.baseChangeComplementEquiv_symm_apply_smul
    (f : Q_W →qᵢ Q_V) (L : Type*) [Field L] [Algebra K L] (c : Kˣ)
    (e : (Q_V.restrict
        (LinearMap.BilinForm.orthogonal Q_V.polarBilin
          (LinearMap.range f.toLinearMap))).IsometryEquiv
      ((hyperbolicSum K j).prod ((c : K) • QuadraticMap.sq)))
    (a : L) (y : (Fin j → Fin 2 → K) × K) :
    (((f.baseChangeComplementEquiv L c e).symm (fun i k ↦ y.1 i k • a, y.2 • a) :
        LinearMap.BilinForm.orthogonal (Q_V.baseChange L).polarBilin
          (LinearMap.range (f.baseChange L).toLinearMap)) : L ⊗[K] V) =
      a ⊗ₜ[K] (e.symm y : V) := by
  let : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  have hmem : a ⊗ₜ[K] (e.symm y : V) ∈
      LinearMap.BilinForm.orthogonal (Q_V.baseChange L).polarBilin
        (LinearMap.range (f.baseChange L).toLinearMap) := by
    rw [← f.baseChange_orthogonal_range L]
    exact Submodule.tmul_mem_baseChange_of_mem a (e.symm y).property
  have hinv :
      (f.orthogonalRangeBaseChangeEquiv L).symm ⟨a ⊗ₜ[K] (e.symm y : V), hmem⟩ =
        a ⊗ₜ[K] e.symm y :=
    (f.orthogonalRangeBaseChangeEquiv L).symm_apply_eq.mpr
      (Subtype.ext (f.coe_orthogonalRangeBaseChangeEquiv_tmul L a (e.symm y)).symm)
  have hf :
      f.baseChangeComplementEquiv L c e ⟨a ⊗ₜ[K] (e.symm y : V), hmem⟩ =
        (fun i k ↦ y.1 i k • a, y.2 • a) := by
    dsimp only [QuadraticMap.Isometry.baseChangeComplementEquiv]
    rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply, hinv,
      IsometryEquiv.baseChangeProd_tmul, e.apply_symm_apply y, IsometryEquiv.prod_apply]
    refine Prod.ext (funext fun i ↦ funext fun k ↦ ?_) ?_
    · exact baseChangeHyperbolicSum_tmul (R := K) j L a y.1 i k
    · rw [IsometryEquiv.trans_apply, IsometryEquiv.ofEq_apply]
      exact baseChangeLine_tmul (c : K) L a y.2
  exact congrArg Subtype.val ((f.baseChangeComplementEquiv L c e).symm_apply_eq.mpr hf.symm)

namespace OrthogonalRelevantPair

/-- Extend scalars of an unframed orthogonal relevant pair to a field extension `L / K`. -/
noncomputable def baseChange (P : OrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L] :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    OrthogonalRelevantPair (Q_W.baseChange L) (Q_V.baseChange L) j :=
  letI : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  { embed := P.embed.baseChange L
    nondegenerate_domain := QuadraticForm.Nondegenerate.baseChange P.nondegenerate_domain
    exists_complement := by
      obtain ⟨c, ⟨e⟩⟩ := P.exists_complement
      exact ⟨Units.map (algebraMap K L : K →* L) c, ⟨P.embed.baseChangeComplementEquiv L c e⟩⟩ }

/-- Scalar extension of `P` extends its underlying isometric embedding `P.embed`. -/
@[simp]
theorem baseChange_embed (P : OrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L] :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    (P.baseChange L).embed = P.embed.baseChange L :=
  (rfl)

/-- Scalar extension commutes with taking the orthogonal complement of `P.embed`. -/
theorem baseChange_orthogonal (P : OrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L] :
    P.orthogonal.baseChange L =
      letI : Invertible (2 : L) :=
        (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
      (P.baseChange L).orthogonal := by
  let : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  rw [orthogonal, P.embed.baseChange_orthogonal_range L, orthogonal, P.baseChange_embed L]

/-- Scalar extension commutes with the stabilizer embedding `SO(Q_W) →* SO(Q_V)`. -/
theorem specialOrthogonalGroupBaseChange_stabilizerHom [FiniteDimensional K W]
    (P : OrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L]
    (g : specialOrthogonalGroup Q_W) :
    letI := P.finiteDimensional_codomain
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    specialOrthogonalGroupBaseChange (A := L) Q_V (P.stabilizerHom g) =
      (P.baseChange L).stabilizerHom (specialOrthogonalGroupBaseChange (A := L) Q_W g) := by
  have := P.finiteDimensional_codomain
  let : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  rw [P.stabilizerHom_def, (P.baseChange L).stabilizerHom_def]
  exact P.embed.specialOrthogonalGroupBaseChange_stabilizerHom P.nondegenerate_domain L g

end OrthogonalRelevantPair

namespace FramedOrthogonalRelevantPair

/-- Extend scalars of a framed orthogonal relevant pair to a field extension `L / K`. -/
noncomputable def baseChange (F : FramedOrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L] :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    FramedOrthogonalRelevantPair (Q_W.baseChange L) (Q_V.baseChange L) j :=
  letI : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  { embed := F.embed.baseChange L
    nondegenerate_domain := QuadraticForm.Nondegenerate.baseChange F.nondegenerate_domain
    lineCoeff := Units.map (algebraMap K L : K →* L) F.lineCoeff
    complementEquiv := F.embed.baseChangeComplementEquiv L F.lineCoeff F.complementEquiv }

/-- Scalar extension of a framed pair extends its underlying isometric embedding `F.embed`. -/
@[simp]
theorem baseChange_embed (F : FramedOrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L] :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    (F.baseChange L).embed = F.embed.baseChange L :=
  (rfl)

/-- Forgetting the framing commutes with scalar extension. -/
@[simp]
theorem baseChange_toOrthogonalRelevantPair (F : FramedOrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L] :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    (F.baseChange L).toOrthogonalRelevantPair =
      F.toOrthogonalRelevantPair.baseChange L := by
  let : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  ext x
  simp

/-- Scalar extension maps the distinguished line coefficient by `algebraMap K L`. -/
@[simp]
theorem baseChange_lineCoeff (F : FramedOrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L] :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    (F.baseChange L).lineCoeff = Units.map (algebraMap K L : K →* L) F.lineCoeff :=
  (rfl)

/-- The inverse framing of the scalar-extended pair maps scaled coordinate tuples to pure
tensors. -/
@[simp]
theorem baseChange_complementEquiv_symm_apply_smul (F : FramedOrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L]
    (a : L) (y : (Fin j → Fin 2 → K) × K) :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    (((F.baseChange L).complementEquiv.symm (fun i k ↦ y.1 i k • a, y.2 • a) :
        LinearMap.BilinForm.orthogonal (Q_V.baseChange L).polarBilin
          (LinearMap.range (F.baseChange L).embed.toLinearMap)) : L ⊗[K] V) =
      a ⊗ₜ[K] (F.complementEquiv.symm y : V) :=
  F.embed.baseChangeComplementEquiv_symm_apply_smul L F.lineCoeff F.complementEquiv a y

/-- The distinguished line vector of the scalar-extended frame is the pure tensor
`1 ⊗ₜ F.lineVector`. -/
@[simp]
theorem baseChange_lineVector (F : FramedOrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L] :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    (F.baseChange L).lineVector = (1 : L) ⊗ₜ[K] F.lineVector := by
  let : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  have h : (fun i k ↦ ((0 : Fin j → Fin 2 → K) i k) • (1 : L), (1 : K) • (1 : L)) =
      ((0 : Fin j → Fin 2 → L), (1 : L)) := by
    ext <;> simp
  rw [lineVector_def, lineVector_def, ← h]
  exact F.baseChange_complementEquiv_symm_apply_smul L 1 (0, 1)

/-- The hyperbolic embedding of the scalar-extended frame maps scaled coordinate tuples to pure
tensors. -/
@[simp]
theorem baseChange_hyperbolicMap_apply (F : FramedOrthogonalRelevantPair Q_W Q_V j)
    (L : Type*) [Field L] [Algebra K L]
    (a : L) (x : Fin j → Fin 2 → K) :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    (F.baseChange L).hyperbolicMap (fun i k ↦ x i k • a) =
      a ⊗ₜ[K] F.hyperbolicMap x := by
  let : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  rw [(F.baseChange L).hyperbolicMap_apply, F.hyperbolicMap_apply]
  simpa using F.baseChange_complementEquiv_symm_apply_smul L a (x, 0)

end FramedOrthogonalRelevantPair

end BaseChange

end TauCeti
