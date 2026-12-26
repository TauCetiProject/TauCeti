/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Cohomology
public import TauCeti.Algebra.Homology.Involution.DualComplex
public import TauCeti.Algebra.Homology.Involution.HomotopyFixedPoints
import Mathlib.Tactic.Ring

/-!
# Graded transposition for coefficient dual complexes

The Hom complex of a pair of chain complexes is computed by regrading them as cochain
complexes. Coefficient duality acts on a homogeneous cochain of degree `n` by reversing its
components and multiplying the component at source degree `p` by `(-1)^(np)` (in cochain
indexing). This signed dualization commutes with the Hom-complex differential.

For a complex `K` whose coefficient bidual map is an isomorphism, graded dualization followed
by inverse biduality gives the involution of `Hom_R(DK,K)`. This includes complexes of finitely
generated projectives with invertible coefficients by
`TauCeti.ModuleWithInvolution.isIso_formDualComplexEval`. In homological indexing a component
mapping `D(K_r)` to `K_s` is transposed with the sign `(-1)^(rs+r+s)` because the differential
of the dual complex incorporates the sign `(-1)^(p+1)` in degree `p` and the bidual map is signed
as well.
For the ordinary dual over a commutative ring, the tensor-to-Hom identification with sign
`(-1)^(rs+r)` identifies this with Koszul interchange. The resulting involution commutes
with the Hom differential, squares to the identity, and respects pushforward along a chain map.

The symmetric structure complex is the homotopy fixed points of this involution, computed by the
standard free resolution of the cyclic group of order two. Its homology in degree `n` is Ranicki's
group of `n`-dimensional symmetric structures. The projection to the coefficient in resolution
degree zero induces the underlying map to the homotopy classes of homogeneous maps `DK → K`.

## Main definitions

* `TauCeti.ModuleWithInvolution.formDualCochain`: graded dualization of a homogeneous map.
* `TauCeti.ModuleWithInvolution.formTransposeCochain`: transposition using signed biduality.
* `TauCeti.ModuleWithInvolution.formHomComplex`: the homological complex of maps `DK → L`.
* `TauCeti.ModuleWithInvolution.formHomComplexTranspose`: transposition of the Hom complex.
* `TauCeti.ModuleWithInvolution.symmetricStructureGroup`: the group of symmetric structures in
  a given degree, with pushforward and the underlying homotopy class.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of rings*,
  arXiv:2009.07225v4, Definition 1.2.19.
* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex ComplexShape CochainComplex.HomComplex

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M)
  {K L : ChainComplex (ModuleCat.{v} R) ℤ} {n m : ℤ}

/-- Dualize a homogeneous map of chain complexes, expressed as a cochain after regrading.
The component at cochain degrees `(p,q)` is the dual of the original component at `(-q,-p)`,
with the sign `(-1)^(np)` for a degree-`n` cochain. -/
def formDualCochain : Cochain (K.restriction embeddingUpIntDownInt)
    (L.restriction embeddingUpIntDownInt) n →+
    Cochain ((J.formDualComplex L).restriction embeddingUpIntDownInt)
      ((J.formDualComplex K).restriction embeddingUpIntDownInt) n where
  toFun z := Cochain.mk fun p q hpq ↦ (n * p).negOnePow •
    ModuleCat.ofHom (J.formDualMap (z.v (-q) (-p) (by omega)).hom)
  map_zero' := by
    ext p q hpq
    simp
  map_add' z z' := by
    ext p q hpq
    simp [smul_add]

/-- The component of graded dualization is the dual component with its Koszul sign. -/
@[simp]
theorem formDualCochain_v (z : Cochain (K.restriction embeddingUpIntDownInt)
    (L.restriction embeddingUpIntDownInt) n) (p q : ℤ) (hpq : p + n = q) :
    (J.formDualCochain z).v p q hpq = (n * p).negOnePow •
      ModuleCat.ofHom (J.formDualMap (z.v (-q) (-p) (by omega)).hom) := (rfl)

/-- Graded dualization commutes with the Hom-complex differential. -/
@[simp]
theorem formDualCochain_δ (z : Cochain (K.restriction embeddingUpIntDownInt)
    (L.restriction embeddingUpIntDownInt) n) :
    J.formDualCochain (δ n m z) = δ n m (J.formDualCochain z) := by
  by_cases hnm : n + 1 = m
  · ext p q hpq : 1
    rw [formDualCochain_v, δ_v n m hnm z (-q) (-p) (by omega) (-(p + 1)) (-(q - 1))
      (by omega) (by omega), δ_v n m hnm (J.formDualCochain z) p q hpq (q - 1) (p + 1)
      rfl rfl, formDualCochain_v, formDualCochain_v]
    refine ModuleCat.hom_ext <| LinearMap.ext fun f ↦ FormDual.ext (J := J) fun x ↦ ?_
    simp only [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_ofHom,
      IsSMulApply.smul_apply, formDualMap_apply, ModuleCat.hom_add, LinearMap.add_apply,
      map_add, map_zsmul, ModuleCat.hom_comp, LinearMap.comp_apply, restriction_d,
      embeddingUpIntDownInt_f, smul_add, smul_smul]
    simp only [IsAddApply.add_apply, IsSMulApply.smul_apply]
    rw [add_comm]
    congr 1 <;> congr 1 <;> norm_cast
    · rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      refine ⟨p + n, ?_⟩
      subst m q
      ring
    · rw [J.formDualMap_apply, J.formDualMap_apply]
    · rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      refine ⟨p - n - 1, ?_⟩
      subst m q
      ring
    · rw [J.formDualMap_apply, J.formDualMap_apply]
  · rw [δ_shape n m hnm, δ_shape n m hnm, map_zero]

/-- The dual of a chain map, regarded as a degree zero cochain, agrees with graded dualization. -/
@[simp]
theorem formDualCochain_ofHom (φ : K ⟶ L) :
    J.formDualCochain (Cochain.ofHom (restrictionMap φ embeddingUpIntDownInt)) =
      Cochain.ofHom (restrictionMap (J.formDualComplexMap φ) embeddingUpIntDownInt) := by
  apply Cochain.ext₀
  intro p
  simp [formDualComplexMap_f]

/-- Dualization reverses homogeneous composition, with the Koszul sign for the two degrees. -/
theorem formDualCochain_comp {N : ChainComplex (ModuleCat.{v} R) ℤ} {k : ℤ}
    (z : Cochain (K.restriction embeddingUpIntDownInt) (L.restriction embeddingUpIntDownInt) n)
    (w : Cochain (L.restriction embeddingUpIntDownInt) (N.restriction embeddingUpIntDownInt) m)
    (h : n + m = k) :
    J.formDualCochain (z.comp w h) = (n * m).negOnePow •
      (J.formDualCochain w).comp (J.formDualCochain z) (by omega) := by
  ext p q hpq : 1
  rw [formDualCochain_v, Cochain.comp_v z w h (-q) (-(p + m)) (-p) (by omega) (by omega),
    Cochain.units_smul_v, Cochain.comp_v _ _ _ p (p + m) q rfl (by omega),
    formDualCochain_v, formDualCochain_v]
  refine ModuleCat.hom_ext <| LinearMap.ext fun f ↦ FormDual.ext (J := J) fun x ↦ ?_
  simp only [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_ofHom,
    IsSMulApply.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply, map_zsmul, smul_smul]
  rw [J.formDualMap_apply, J.formDualMap_apply, J.formDualMap_apply]
  congr 1
  norm_cast
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  refine ⟨-(n * m), ?_⟩
  subst k
  ring

/-- The signed bidual map is natural on all homogeneous cochains. -/
theorem formDualComplexEval_naturality_cochain (z : Cochain (K.restriction embeddingUpIntDownInt)
    (L.restriction embeddingUpIntDownInt) n) :
    z.comp (Cochain.ofHom (restrictionMap (J.formDualComplexEval L) embeddingUpIntDownInt))
        (add_zero n) =
      (Cochain.ofHom (restrictionMap (J.formDualComplexEval K) embeddingUpIntDownInt)).comp
        (J.formDualCochain (J.formDualCochain z)) (zero_add n) := by
  ext p q hpq : 1
  simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    restrictionMap_f, embeddingUpIntDownInt_f, formDualCochain_v]
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ FormDual.ext (J := J) fun f ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Units.smul_def, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, ModuleCat.hom_ofHom, IsSMulApply.smul_apply]
  rw [J.formDualMap_apply, formDualComplexEval_f_apply, formDualComplexEval_f_apply]
  simp only [LinearMap.smul_apply, IsSMulApply.smul_apply, map_zsmul]
  rw [J.formDualMap_apply]
  -- Transport through the double reversal of the grading commutes with the component of z.
  have key {a b : ℤ} (ha : p = a) (hb : q = b) :
      z.v p q hpq ≫ (L.XIsoOfEq (congrArg Neg.neg hb)).hom =
        (K.XIsoOfEq (congrArg Neg.neg ha)).hom ≫ z.v a b (by omega) := by
    subst a b
    simp
  simp only [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
  rw [key (neg_neg p).symm (neg_neg q).symm]
  simp only [Units.smul_def, smul_smul]
  congr 1
  norm_cast
  rw [← Int.negOnePow_add, ← Int.negOnePow_add]
  have he : n * p + (-p + n * -q) = -p + -(n * n) := by
    subst q
    ring
  rw [he, ← hpq, neg_add, Int.negOnePow_add, Int.negOnePow_add]
  simp

/-- The graded transpose of a map from the coefficient dual of `K` to `L`, when `K` is
reflexive, is a map from the coefficient dual of `L` to `K`. It is graded dualization followed
by the inverse of the signed bidual map of `K`. -/
def formTransposeCochain [IsIso (J.formDualComplexEval K)] :
    Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n →+
    Cochain ((J.formDualComplex L).restriction embeddingUpIntDownInt)
      (K.restriction embeddingUpIntDownInt) n where
  toFun z := (J.formDualCochain z).comp
    (Cochain.ofHom (restrictionMap (inv (J.formDualComplexEval K)) embeddingUpIntDownInt))
    (add_zero n)
  map_zero' := by simp
  map_add' z z' := by simp [Cochain.add_comp]

/-- The component formula for graded transposition, including the inverse bidual map. -/
@[simp]
theorem formTransposeCochain_v [IsIso (J.formDualComplexEval K)]
    (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n) (p q : ℤ) (hpq : p + n = q) :
    (J.formTransposeCochain z).v p q hpq =
      (n * p).negOnePow • ModuleCat.ofHom (J.formDualMap (z.v (-q) (-p) (by omega)).hom) ≫
        (inv (J.formDualComplexEval K)).f (-q) := by
  simp [formTransposeCochain]

/-- Evaluation of the transpose on two coefficient functionals, with the sign from graded
dualization and signed biduality. -/
theorem formTransposeCochain_v_apply [IsIso (J.formDualComplexEval K)]
    (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n) (p q : ℤ) (hpq : p + n = q)
    (g : (J.formDualComplex L).X (-p)) (f : (J.formDualComplex K).X (-(-q))) :
    J (f ((K.XIsoOfEq (neg_neg (-q)).symm).hom.hom
      (((J.formTransposeCochain z).v p q hpq).hom g))) =
      (n * p + q).negOnePow • g ((z.v (-q) (-p) (by omega)).hom f) := by
  rw [formTransposeCochain_v]
  simp only [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_ofHom, map_zsmul]
  rw [inv_formDualComplexEval_f_apply, formDualMap_apply]
  simp only [Int.negOnePow_neg, Units.smul_def, smul_smul]
  rw [← Units.val_mul, ← Int.negOnePow_add]

/-- Transposition commutes with the Hom-complex differential. -/
@[simp]
theorem formTransposeCochain_δ [IsIso (J.formDualComplexEval K)]
    (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n) :
    J.formTransposeCochain (δ n m z) = δ n m (J.formTransposeCochain z) := by
  simp only [formTransposeCochain, AddMonoidHom.coe_mk, ZeroHom.coe_mk, formDualCochain_δ,
    δ_comp_ofHom]

/-- On degree-zero cocycles given by chain maps, the transpose is the usual dual map followed
by inverse biduality. -/
@[simp]
theorem formTransposeCochain_ofHom [IsIso (J.formDualComplexEval K)]
    (φ : J.formDualComplex K ⟶ L) :
    J.formTransposeCochain (Cochain.ofHom (restrictionMap φ embeddingUpIntDownInt)) =
      Cochain.ofHom (restrictionMap (J.formDualComplexMap φ ≫ inv (J.formDualComplexEval K))
        embeddingUpIntDownInt) := by
  simp only [formTransposeCochain, AddMonoidHom.coe_mk, ZeroHom.coe_mk, formDualCochain_ofHom,
    ← Cochain.ofHom_comp, ← restrictionMap_comp]

/-- Transposition is involutive on homogeneous maps between reflexive complexes. -/
@[simp]
theorem formTransposeCochain_formTransposeCochain [IsIso (J.formDualComplexEval K)]
    [IsIso (J.formDualComplexEval L)]
    (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n) :
    J.formTransposeCochain (J.formTransposeCochain z) = z := by
  simp only [formTransposeCochain, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [formDualCochain_comp, mul_zero, Int.negOnePow_zero, one_smul,
    formDualCochain_ofHom, formDualComplexMap_inv_formDualComplexEval,
    ← formDualComplexEval_naturality_cochain]
  rw [Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp, ← restrictionMap_comp,
    IsIso.hom_inv_id, restrictionMap_id, Cochain.comp_id]

/-! ### Naturality of transposition -/

variable {K' L' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- The maps `φ : K ⟶ K'` and `ψ : L ⟶ L'` act on the cochains from `DK` to `L`
by precomposing with the dual of `φ` and postcomposing with `ψ`. -/
def formCochainMap (φ : K ⟶ K') (ψ : L ⟶ L') :
    Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n →+
    Cochain ((J.formDualComplex K').restriction embeddingUpIntDownInt)
      (L'.restriction embeddingUpIntDownInt) n where
  toFun z := ((Cochain.ofHom (restrictionMap (J.formDualComplexMap φ) embeddingUpIntDownInt)).comp z
    (zero_add n)).comp (Cochain.ofHom (restrictionMap ψ embeddingUpIntDownInt)) (add_zero n)
  map_zero' := by simp
  map_add' z z' := by simp [Cochain.comp_add, Cochain.add_comp]

/-- The component formula for the map of cochains induced by two chain maps. -/
@[simp]
theorem formCochainMap_v (φ : K ⟶ K') (ψ : L ⟶ L')
    (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n) (p q : ℤ) (hpq : p + n = q) :
    (J.formCochainMap φ ψ z).v p q hpq =
      (J.formDualComplexMap φ).f (-p) ≫ z.v p q hpq ≫ ψ.f (-q) := by
  simp [formCochainMap]

/-- The identity maps induce the identity on cochains. -/
@[simp]
theorem formCochainMap_id
    (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n) :
    J.formCochainMap (𝟙 K) (𝟙 L) z = z := by
  ext p q hpq
  simp

/-- The induced maps on cochains respect composition in both arguments. -/
@[simp]
theorem formCochainMap_comp {K'' L'' : ChainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ K') (φ' : K' ⟶ K'') (ψ : L ⟶ L') (ψ' : L' ⟶ L'')
    (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n) :
    J.formCochainMap (φ ≫ φ') (ψ ≫ ψ') z =
      J.formCochainMap φ' ψ' (J.formCochainMap φ ψ z) := by
  ext p q hpq
  simp [formDualComplexMap_comp, Category.assoc]

/-- The induced map on cochains commutes with the Hom-complex differential. -/
@[simp]
theorem formCochainMap_δ (φ : K ⟶ K') (ψ : L ⟶ L')
    (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n) :
    J.formCochainMap φ ψ (δ n m z) = δ n m (J.formCochainMap φ ψ z) := by
  simp [formCochainMap]

/-- Naturality of graded transposition, interchanging the two maps. -/
theorem formTransposeCochain_formCochainMap [IsIso (J.formDualComplexEval K)]
    [IsIso (J.formDualComplexEval K')] (φ : K ⟶ K') (ψ : L ⟶ L')
    (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) n) :
    J.formTransposeCochain (J.formCochainMap φ ψ z) =
      J.formCochainMap ψ φ (J.formTransposeCochain z) := by
  have hφ : J.formDualComplexMap (J.formDualComplexMap φ) ≫ inv (J.formDualComplexEval K') =
      inv (J.formDualComplexEval K) ≫ φ := by
    rw [IsIso.eq_inv_comp, ← formDualComplexEval_naturality_assoc,
      IsIso.hom_inv_id, Category.comp_id]
  simp only [formTransposeCochain, AddMonoidHom.coe_mk, ZeroHom.coe_mk, formCochainMap,
    formDualCochain_comp, mul_zero, zero_mul, Int.negOnePow_zero, one_smul, formDualCochain_ofHom]
  simp only [Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp,
    ← restrictionMap_comp, hφ]

/-! ### The transposition of the chain Hom complex -/

variable (K L) in
/-- The homological Hom complex `Hom_R(DK,L)` used for symmetric structures: the integer-linear
Hom complex of the two regraded complexes, returned to homological indexing. Thus its term in
degree `n` consists of cochains of degree `-n` from the regraded dual of `K` to the regraded `L`. -/
abbrev formHomComplex : ChainComplex (ModuleCat.{v} ℤ) ℤ :=
  (CochainComplex.linearHomComplex ℤ ((J.formDualComplex K).restriction embeddingUpIntDownInt)
    (L.restriction embeddingUpIntDownInt)).restriction embeddingDownIntUpInt

variable (K L) in
/-- Transposition on the Hom complex `Hom_R(DK,L) ⟶ Hom_R(DL,K)`. -/
def formHomComplexTranspose [IsIso (J.formDualComplexEval K)] :
    J.formHomComplex K L ⟶ J.formHomComplex L K where
  f n := ModuleCat.ofHom J.formTransposeCochain.toIntLinearMap
  comm' p q _ := by
    ext z
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, restriction_d,
      embeddingDownIntUpInt_f]
    rw [CochainComplex.linearHomComplex_d_hom_apply, CochainComplex.linearHomComplex_d_hom_apply]
    simp only [ModuleCat.hom_ofHom, AddMonoidHom.coe_toIntLinearMap]
    exact (J.formTransposeCochain_δ z).symm

/-- The component of the chain transpose is the graded transpose. -/
@[simp]
theorem formHomComplexTranspose_f_apply [IsIso (J.formDualComplexEval K)]
    (i : ℤ) (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) (-i)) :
    (dsimp% only [restriction_X, embeddingDownIntUpInt_f, CochainComplex.linearHomComplex_X]
      ModuleCat.Hom.hom ((J.formHomComplexTranspose K L).f i)) z =
        J.formTransposeCochain z := (rfl)

/-- Transposing twice is the identity of the Hom complex. In particular, when `K = L`,
transposition determines an action of the cyclic group of order two. -/
@[reassoc (attr := simp)]
theorem formHomComplexTranspose_comp_formHomComplexTranspose [IsIso (J.formDualComplexEval K)]
    [IsIso (J.formDualComplexEval L)] :
    J.formHomComplexTranspose K L ≫ J.formHomComplexTranspose L K = 𝟙 _ := by
  ext i z
  simp only [comp_f, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, id_f,
    ModuleCat.hom_id, LinearMap.id_coe, id_eq]
  rw [J.formHomComplexTranspose_f_apply, J.formHomComplexTranspose_f_apply]
  exact J.formTransposeCochain_formTransposeCochain z

/-- The chain map of Hom complexes induced by maps of the two arguments. -/
def formHomComplexMap (φ : K ⟶ K') (ψ : L ⟶ L') :
    J.formHomComplex K L ⟶ J.formHomComplex K' L' :=
  restrictionMap
    (linearHomComplexPrecomp ℤ
      (restrictionMap (J.formDualComplexMap φ) embeddingUpIntDownInt) _ ≫
      linearHomComplexPostcomp ℤ _ (restrictionMap ψ embeddingUpIntDownInt))
    embeddingDownIntUpInt

/-- The component of the map of Hom complexes is the induced map of cochains. -/
@[simp]
theorem formHomComplexMap_f_apply (φ : K ⟶ K') (ψ : L ⟶ L') (i : ℤ)
    (z : Cochain ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) (-i)) :
    (dsimp% only [restriction_X, embeddingDownIntUpInt_f, CochainComplex.linearHomComplex_X]
      ModuleCat.Hom.hom ((J.formHomComplexMap φ ψ).f i)) z =
        J.formCochainMap φ ψ z := by
  simp [formHomComplexMap, formCochainMap, ModuleCat.hom_comp]

/-- The identity maps induce the identity of the Hom complex. -/
@[simp]
theorem formHomComplexMap_id : J.formHomComplexMap (𝟙 K) (𝟙 L) = 𝟙 _ := by
  simp [formHomComplexMap]

/-- The maps on Hom complexes respect composition in both arguments. -/
@[simp, reassoc]
theorem formHomComplexMap_comp {K'' L'' : ChainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ K') (φ' : K' ⟶ K'') (ψ : L ⟶ L') (ψ' : L' ⟶ L'') :
    J.formHomComplexMap (φ ≫ φ') (ψ ≫ ψ') =
      J.formHomComplexMap φ ψ ≫ J.formHomComplexMap φ' ψ' := by
  simp only [formHomComplexMap, ← restrictionMap_comp]
  congr 1
  simp only [formDualComplexMap_comp, restrictionMap_comp, linearHomComplexPrecomp_comp,
    linearHomComplexPostcomp_comp, Category.assoc]
  rw [← Category.assoc
    (linearHomComplexPrecomp ℤ (restrictionMap (J.formDualComplexMap φ') _) _)
    (linearHomComplexPostcomp ℤ _ (restrictionMap ψ _)),
    linearHomComplexPrecomp_postcomp_comm, Category.assoc]

/-- The map of Hom complexes intertwines transposition and the map with exchanged arguments. -/
@[reassoc]
theorem formHomComplexMap_comp_formHomComplexTranspose [IsIso (J.formDualComplexEval K)]
    [IsIso (J.formDualComplexEval K')] (φ : K ⟶ K') (ψ : L ⟶ L') :
    J.formHomComplexMap φ ψ ≫ J.formHomComplexTranspose K' L' =
      J.formHomComplexTranspose K L ≫ J.formHomComplexMap ψ φ := by
  ext i z
  simp only [comp_f, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  rw [J.formHomComplexMap_f_apply φ ψ i z, J.formHomComplexTranspose_f_apply,
    J.formHomComplexTranspose_f_apply i z, J.formHomComplexMap_f_apply]
  exact J.formTransposeCochain_formCochainMap φ ψ z

variable (K L) in
/-- The homology of the Hom complex in degree `n` is the group of homotopy classes of
maps `DK ⟶ L[-n]` in cohomological indexing, where both chain complexes are regraded
as cochain complexes. -/
def formHomComplexHomologyEquiv (n : ℤ) : (J.formHomComplex K L).homology n ≃+
    ((HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).obj
      ((J.formDualComplex K).restriction embeddingUpIntDownInt) ⟶
      (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).obj
        ((L.restriction embeddingUpIntDownInt)⟦-n⟧)) :=
  -- Use the integer action inherited from the linear structure of the quotient category.
  @LinearEquiv.toAddEquiv ℤ ℤ _ _ _ _ _ _ _ _ _ _ _
    (@Linear.homModule ℤ _ _ _ _ (HomotopyCategory.instLinear (ModuleCat.{v} R) (.up ℤ)) _ _)
    (restrictionLinearHomComplexHomologyLinearEquiv ℤ _ _ n)

/-- The comparison sends the class of a cycle to the homotopy class of its cocycle. -/
theorem formHomComplexHomologyEquiv_homologyπ (n : ℤ) (x : (J.formHomComplex K L).cycles n)
    (z : Cocycle ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (L.restriction embeddingUpIntDownInt) (-n))
    (hz : (J.formHomComplex K L).iCycles n x = (z : Cochain _ _ (-n))) :
    J.formHomComplexHomologyEquiv K L n ((J.formHomComplex K L).homologyπ n x) =
      (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map
        (Cocycle.equivHomShift.symm z) := by
  simpa only [formHomComplexHomologyEquiv, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply] using
    restrictionLinearHomComplexHomologyLinearEquiv_homologyπ ℤ x z hz

/-- The Hom-complex comparison intertwines the induced map with composition in the homotopy
category. -/
theorem formHomComplexHomologyEquiv_homologyMap (φ : K ⟶ K') (ψ : L ⟶ L') (n : ℤ)
    (z : (J.formHomComplex K L).homology n) :
    J.formHomComplexHomologyEquiv K' L' n (homologyMap (J.formHomComplexMap φ ψ) n z) =
      (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map
        (restrictionMap (J.formDualComplexMap φ) embeddingUpIntDownInt) ≫
      J.formHomComplexHomologyEquiv K L n z ≫
        (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map
          ((restrictionMap ψ embeddingUpIntDownInt)⟦-n⟧') := by
  simpa only [formHomComplexMap, formHomComplexHomologyEquiv, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply] using
    restrictionLinearHomComplexHomologyLinearEquiv_homologyMap_precomp_postcomp ℤ
      (restrictionMap (J.formDualComplexMap φ) embeddingUpIntDownInt)
      (restrictionMap ψ embeddingUpIntDownInt) n z

variable (K) in
/-- The complex of homotopy fixed points of transposition on `Hom_R(DK,K)`, computed with
Ranicki's standard free resolution of the trivial cyclic-group module. -/
abbrev symmetricStructureComplex [IsIso (J.formDualComplexEval K)] :
    ChainComplex (ModuleCat.{v} ℤ) ℤ :=
  (J.formHomComplex K K).homotopyFixedPoints (J.formHomComplexTranspose K K)
    J.formHomComplexTranspose_comp_formHomComplexTranspose

variable (K) in
/-- The map forgetting the higher coherence data of a symmetric structure, by taking the
coefficient at resolution degree zero. -/
def symmetricStructureComplexπ [IsIso (J.formDualComplexEval K)] :
    J.symmetricStructureComplex K ⟶ J.formHomComplex K K :=
  (J.formHomComplex K K).homotopyFixedPointsπ (J.formHomComplexTranspose K K)
    J.formHomComplexTranspose_comp_formHomComplexTranspose

/-- The coefficient of resolution degree zero in the map which forgets the higher coherence. -/
@[simp]
theorem symmetricStructureComplexπ_f [IsIso (J.formDualComplexEval K)] (n : ℤ) :
    (J.symmetricStructureComplexπ K).f n = (J.formHomComplex K K).homotopyFixedPointsCoeff
      (J.formHomComplexTranspose K K) J.formHomComplexTranspose_comp_formHomComplexTranspose n 0 ≫
        ((J.formHomComplex K K).XIsoOfEq (add_zero n)).hom := by
  simp [symmetricStructureComplexπ, ChainComplex.homotopyFixedPointsπ_f]

/-- A map of reflexive chain complexes pushes forward symmetric structure complexes. -/
def symmetricStructureComplexMap [IsIso (J.formDualComplexEval K)]
    [IsIso (J.formDualComplexEval L)] (φ : K ⟶ L) :
    J.symmetricStructureComplex K ⟶ J.symmetricStructureComplex L :=
  ChainComplex.homotopyFixedPointsMap J.formHomComplexTranspose_comp_formHomComplexTranspose
    J.formHomComplexTranspose_comp_formHomComplexTranspose (J.formHomComplexMap φ φ)
    (J.formHomComplexMap_comp_formHomComplexTranspose φ φ).symm

/-- Each component in the standard resolution is pushed forward by the map of Hom complexes. -/
@[reassoc (attr := simp)]
theorem symmetricStructureComplexMap_f_coeff [IsIso (J.formDualComplexEval K)]
    [IsIso (J.formDualComplexEval L)] (φ : K ⟶ L) (n : ℤ) (s : ℕ) :
    (J.symmetricStructureComplexMap φ).f n ≫ (J.formHomComplex L L).homotopyFixedPointsCoeff
        (J.formHomComplexTranspose L L)
        J.formHomComplexTranspose_comp_formHomComplexTranspose n s =
      (J.formHomComplex K K).homotopyFixedPointsCoeff (J.formHomComplexTranspose K K)
        J.formHomComplexTranspose_comp_formHomComplexTranspose n s ≫
        (J.formHomComplexMap φ φ).f (n + s) := by
  rw [symmetricStructureComplexMap]
  exact ChainComplex.homotopyFixedPointsMap_f_coeff ..

/-- The identity induces the identity on symmetric structure complexes. -/
@[simp]
theorem symmetricStructureComplexMap_id [IsIso (J.formDualComplexEval K)] :
    J.symmetricStructureComplexMap (𝟙 K) = 𝟙 _ := by
  simp [symmetricStructureComplexMap, ChainComplex.homotopyFixedPointsMap_id]

/-- Pushforward of symmetric structure complexes respects composition. -/
@[simp, reassoc]
theorem symmetricStructureComplexMap_comp {N : ChainComplex (ModuleCat.{v} R) ℤ}
    [IsIso (J.formDualComplexEval K)] [IsIso (J.formDualComplexEval L)]
    [IsIso (J.formDualComplexEval N)] (φ : K ⟶ L) (ψ : L ⟶ N) :
    J.symmetricStructureComplexMap (φ ≫ ψ) =
      J.symmetricStructureComplexMap φ ≫ J.symmetricStructureComplexMap ψ := by
  simp only [symmetricStructureComplexMap, formHomComplexMap_comp]
  rw [ChainComplex.homotopyFixedPointsMap_comp]

/-- The map which forgets higher coherence data commutes with pushforward. -/
@[reassoc (attr := simp)]
theorem symmetricStructureComplexMap_comp_symmetricStructureComplexπ
    [IsIso (J.formDualComplexEval K)]
    [IsIso (J.formDualComplexEval L)] (φ : K ⟶ L) :
    J.symmetricStructureComplexMap φ ≫ J.symmetricStructureComplexπ L =
      J.symmetricStructureComplexπ K ≫ J.formHomComplexMap φ φ := by
  simp [symmetricStructureComplexMap, symmetricStructureComplexπ]

variable (K) in
/-- Ranicki's group of `n`-dimensional symmetric structures on a reflexive chain complex.
A class is the homology in degree `n` of the homotopy fixed-point complex. -/
abbrev symmetricStructureGroup [IsIso (J.formDualComplexEval K)] (n : ℤ) :
    ModuleCat.{v} ℤ := (J.symmetricStructureComplex K).homology n

variable (K) in
/-- The underlying homology class of a symmetric structure in the Hom complex `Hom_R(DK,K)`. -/
def symmetricStructureGroupForget [IsIso (J.formDualComplexEval K)] (n : ℤ) :
    J.symmetricStructureGroup K n ⟶ (J.formHomComplex K K).homology n :=
  homologyMap (J.symmetricStructureComplexπ K) n

/-- The underlying class of a symmetric structure is invariant under transposition. -/
@[reassoc (attr := simp)]
theorem symmetricStructureGroupForget_comp_homologyMap_formHomComplexTranspose
    [IsIso (J.formDualComplexEval K)] (n : ℤ) :
    J.symmetricStructureGroupForget K n ≫ homologyMap (J.formHomComplexTranspose K K) n =
      J.symmetricStructureGroupForget K n := by
  rw [symmetricStructureGroupForget, symmetricStructureComplexπ, ← homologyMap_comp]
  exact (ChainComplex.homotopyFixedPointsπHomotopy ..).homologyMap_eq n

/-- Forgetting higher coefficients sends a cycle class to the class of its degree-zero
coefficient. -/
@[reassoc (attr := simp)]
theorem homologyπ_symmetricStructureGroupForget [IsIso (J.formDualComplexEval K)] (n : ℤ) :
    (J.symmetricStructureComplex K).homologyπ n ≫ J.symmetricStructureGroupForget K n =
      cyclesMap (J.symmetricStructureComplexπ K) n ≫ (J.formHomComplex K K).homologyπ n := by
  simp [symmetricStructureGroupForget]

variable (K) in
/-- The underlying homotopy class of a symmetric structure. It is the morphism from the
regraded coefficient dual to the target shifted by `-n` in the homotopy category. This is the
morphism whose invertibility expresses Poincaré nondegeneracy. -/
def symmetricStructureUnderlyingHom [IsIso (J.formDualComplexEval K)] (n : ℤ) :
    J.symmetricStructureGroup K n →+
      ((HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).obj
        ((J.formDualComplex K).restriction embeddingUpIntDownInt) ⟶
        (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).obj
          ((K.restriction embeddingUpIntDownInt)⟦-n⟧)) :=
  (J.formHomComplexHomologyEquiv K K n).toAddMonoidHom.comp
    (J.symmetricStructureGroupForget K n).hom.toAddMonoidHom

/-- The underlying homotopy class is obtained by forgetting higher coefficients. -/
theorem symmetricStructureUnderlyingHom_apply [IsIso (J.formDualComplexEval K)]
    (n : ℤ) (q : J.symmetricStructureGroup K n) :
    J.symmetricStructureUnderlyingHom K n q =
      J.formHomComplexHomologyEquiv K K n (J.symmetricStructureGroupForget K n q) := (rfl)

/-- The underlying homotopy class of a symmetric structure represented by a cycle is the
homotopy class of its degree-zero coefficient, viewed as a cocycle in the cochain Hom complex. -/
theorem symmetricStructureUnderlyingHom_homologyπ [IsIso (J.formDualComplexEval K)]
    (n : ℤ) (x : (J.symmetricStructureComplex K).cycles n)
    (z : Cocycle ((J.formDualComplex K).restriction embeddingUpIntDownInt)
      (K.restriction embeddingUpIntDownInt) (-n))
    (hz : (J.symmetricStructureComplexπ K).f n ((J.symmetricStructureComplex K).iCycles n x) =
      (z : Cochain _ _ (-n))) :
    J.symmetricStructureUnderlyingHom K n ((J.symmetricStructureComplex K).homologyπ n x) =
      (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map
        (Cocycle.equivHomShift.symm z) := by
  have h := congr($(J.homologyπ_symmetricStructureGroupForget n) x)
  simp only [ConcreteCategory.comp_apply] at h
  rw [symmetricStructureUnderlyingHom_apply, h]
  apply J.formHomComplexHomologyEquiv_homologyπ
  have hi := congr($(cyclesMap_i (J.symmetricStructureComplexπ K) n) x)
  simp only [ConcreteCategory.comp_apply] at hi
  exact hi.trans hz

/-- Pushforward of symmetric structure classes along a map of reflexive complexes. -/
def symmetricStructureGroupMap [IsIso (J.formDualComplexEval K)]
    [IsIso (J.formDualComplexEval L)] (φ : K ⟶ L) (n : ℤ) :
    J.symmetricStructureGroup K n ⟶ J.symmetricStructureGroup L n :=
  homologyMap (J.symmetricStructureComplexMap φ) n

/-- Pushforward of the class of a cycle is the class of its image. -/
@[reassoc (attr := simp)]
theorem homologyπ_symmetricStructureGroupMap [IsIso (J.formDualComplexEval K)]
    [IsIso (J.formDualComplexEval L)] (φ : K ⟶ L) (n : ℤ) :
    (J.symmetricStructureComplex K).homologyπ n ≫ J.symmetricStructureGroupMap φ n =
      cyclesMap (J.symmetricStructureComplexMap φ) n ≫
        (J.symmetricStructureComplex L).homologyπ n := by
  simp [symmetricStructureGroupMap]

/-- The identity induces the identity on symmetric structure classes. -/
@[simp]
theorem symmetricStructureGroupMap_id [IsIso (J.formDualComplexEval K)] (n : ℤ) :
    J.symmetricStructureGroupMap (𝟙 K) n = 𝟙 _ := by
  simp [symmetricStructureGroupMap]

/-- Pushforward of symmetric structure classes respects composition. -/
@[simp, reassoc]
theorem symmetricStructureGroupMap_comp {N : ChainComplex (ModuleCat.{v} R) ℤ}
    [IsIso (J.formDualComplexEval K)] [IsIso (J.formDualComplexEval L)]
    [IsIso (J.formDualComplexEval N)] (φ : K ⟶ L) (ψ : L ⟶ N) (n : ℤ) :
    J.symmetricStructureGroupMap (φ ≫ ψ) n =
      J.symmetricStructureGroupMap φ n ≫ J.symmetricStructureGroupMap ψ n := by
  simp [symmetricStructureGroupMap, homologyMap_comp]

/-- Forgetting the higher components of a symmetric structure is natural for pushforward. -/
@[reassoc (attr := simp)]
theorem symmetricStructureGroupMap_comp_symmetricStructureGroupForget
    [IsIso (J.formDualComplexEval K)]
    [IsIso (J.formDualComplexEval L)] (φ : K ⟶ L) (n : ℤ) :
    J.symmetricStructureGroupMap φ n ≫ J.symmetricStructureGroupForget L n =
      J.symmetricStructureGroupForget K n ≫ homologyMap (J.formHomComplexMap φ φ) n := by
  rw [symmetricStructureGroupMap, symmetricStructureGroupForget, symmetricStructureGroupForget,
    ← homologyMap_comp, ← homologyMap_comp,
    symmetricStructureComplexMap_comp_symmetricStructureComplexπ]

/-- The underlying homotopy class is natural under pushforward of symmetric structures. -/
@[simp]
theorem symmetricStructureUnderlyingHom_symmetricStructureGroupMap
    [IsIso (J.formDualComplexEval K)] [IsIso (J.formDualComplexEval L)]
    (φ : K ⟶ L) (n : ℤ) (q : J.symmetricStructureGroup K n) :
    J.symmetricStructureUnderlyingHom L n (J.symmetricStructureGroupMap φ n q) =
      (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map
        (restrictionMap (J.formDualComplexMap φ) embeddingUpIntDownInt) ≫
      J.symmetricStructureUnderlyingHom K n q ≫
        (HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map
          ((restrictionMap φ embeddingUpIntDownInt)⟦-n⟧') := by
  have h := congr($(J.symmetricStructureGroupMap_comp_symmetricStructureGroupForget φ n) q)
  simp only [ConcreteCategory.comp_apply] at h
  simp only [symmetricStructureUnderlyingHom_apply, h, formHomComplexHomologyEquiv_homologyMap]

end TauCeti.ModuleWithInvolution
