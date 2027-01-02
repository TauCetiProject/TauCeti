/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Jacobi.Defect.Spans
public import TauCeti.Algebra.Vertex.Comparison.Fields
public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Representation

/-!
# Weak modules from the mode Lie algebra

A pointwise truncated representation with the vacuum identity gives a weak module
after quotienting by the stable span of its signed Jacobi defects. The projected
mode identity defines the unique lift to each genuine weak target.

See Dong–Li–Mason, Vertex operator algebras and associative algebras,
q-alg/9612010v1, §4, pp. 12–14, especially (4.1)–(4.9). The pole −1 comparison
uses the Lean_VOA source at commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
-/

public section

namespace TauCeti.FormalVertexAxioms.ModeQuotient.TruncatedModeAction

variable {K V M W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]

variable (D : TruncatedModeAction K V M)

/-- Descend each mode to the quotient by a mode-stable submodule. -/
@[expose] def quotientModes (P : Submodule K M) (hP : D.IsModeStable P) : RawModeMap K V (M ⧸ P) :=
  fun n =>
    { toFun a := P.mapQ P (D.A n a) (fun _ hx => hP a n hx)
      map_add' a b := by
        apply P.quot_hom_ext
        intro x
        change P.mkQ (D.A n (a + b) x) = P.mkQ (D.A n a x) + P.mkQ (D.A n b x)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' s a := by
        apply P.quot_hom_ext
        intro x
        change P.mkQ (D.A n (s • a) x) = s • P.mkQ (D.A n a x)
        rw [map_smul, LinearMap.smul_apply, map_smul] }

@[simp] theorem quotientModes_mkQ (P : Submodule K M) (hP : D.IsModeStable P)
    (a : V) (n : ℤ) (x : M) :
    D.quotientModes P hP n a (P.mkQ x) = P.mkQ (D.A n a x) := rfl

private theorem quotientModes_truncated (P : Submodule K M) (hP : D.IsModeStable P)
    (a : V) (q : M ⧸ P) (n : ℤ) :
    ∃ N : ℕ, ∀ i ≥ N, D.quotientModes P hP (n + (i : ℤ)) a q = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P q
  obtain ⟨N, hN⟩ := D.vectorTr a x n
  exact ⟨N, fun i hi => by
    change D.quotientModes P hP (n + (i : ℤ)) a (P.mkQ x) = 0
    rw [quotientModes_mkQ, hN i hi, map_zero]⟩

private theorem quotientModes_vacuum (P : Submodule K M) (hP : D.IsModeStable P)
    (vac : V) (hVac : ∀ n x, D.A n vac x = if n = -1 then x else 0)
    (n : ℤ) (q : M ⧸ P) : D.quotientModes P hP n vac q = if n = -1 then q else 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P q
  change D.quotientModes P hP n vac (P.mkQ x) = if n = -1 then P.mkQ x else 0
  rw [quotientModes_mkQ, hVac]
  split <;> simp

/-- The mode-stable span of the signed defects on all input vectors. -/
abbrev defectSpan : Submodule K M := D.stableSpan (D.allDefectGenerators Set.univ)

private theorem quotientModes_jacobi (P : Submodule K M) (hP : D.IsModeStable P)
    (hDefect : D.defectSpan ≤ P) (a b : V) (m p r : ℤ) (q : M ⧸ P) :
    signedJacobiDefect (rawMode (D.quotientModes P hP)) (stateMode D.Y) a b m p r q = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P q
  have h := signedJacobiDefect_map (rawMode D.A) (rawMode (D.quotientModes P hP))
    (stateMode D.Y) P.mkQ.toAddMonoidHom (fun n u z => (D.quotientModes_mkQ P hP u n z).symm)
    a b m p r x (D.stateTr a b p) D.vectorTr
  change P.mkQ (D.jacobiDefect a b m p r x) =
    signedJacobiDefect (rawMode (D.quotientModes P hP)) (stateMode D.Y) a b m p r (P.mkQ x) at h
  change signedJacobiDefect (rawMode (D.quotientModes P hP)) (stateMode D.Y) a b m p r (P.mkQ x) = 0
  rw [← h, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hDefect (D.mem_stableSpan ⟨a, b, m, p, r, x, Set.mem_univ _, rfl⟩)

/-- Any linear map intertwining the raw modes into a Jacobi action kills
the defect span and descends uniquely as an intertwining map. -/
private theorem quotientModes_lift_existsUnique (B : RawModeMap K V W) (f : M →ₗ[K] W)
    (hmap : ∀ a n x, f (D.A n a x) = B n a (f x))
    (hB : ∀ a b m p r w, signedJacobiDefect (rawMode B) (stateMode D.Y) a b m p r w = 0) :
    ∃! g : (M ⧸ D.defectSpan) →ₗ[K] W,
      g.comp D.defectSpan.mkQ = f ∧
      ∀ a n q, g (D.quotientModes D.defectSpan (D.stableSpan_isModeStable _) n a q) = B n a (g q) := by
  have hKer : D.defectSpan ≤ f.ker := by
    apply D.stableSpan_le
    · intro a n x hx
      rw [LinearMap.mem_ker, hmap, LinearMap.mem_ker.mp hx, map_zero]
    · rintro _ ⟨a, b, m, p, r, x, _, rfl⟩
      apply LinearMap.mem_ker.mpr
      exact (signedJacobiDefect_map (rawMode D.A) (rawMode B) (stateMode D.Y) f.toAddMonoidHom
        (fun n u z => hmap u n z) a b m p r x (D.stateTr a b p) D.vectorTr).trans (hB a b m p r (f x))
  let g : (M ⧸ D.defectSpan) →ₗ[K] W := D.defectSpan.liftQ f hKer
  have gmk (x : M) : g (D.defectSpan.mkQ x) = f x := rfl
  refine ⟨g, ⟨LinearMap.ext gmk, ?_⟩, ?_⟩
  · intro a n q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D.defectSpan q
    change g (D.quotientModes D.defectSpan (D.stableSpan_isModeStable _) n a (D.defectSpan.mkQ x)) =
      B n a (g (D.defectSpan.mkQ x))
    rw [quotientModes_mkQ, gmk, gmk, hmap]
  · intro g' hg'
    apply D.defectSpan.quot_hom_ext
    intro x
    exact (LinearMap.congr_fun hg'.1 x).trans (gmk x).symm


end TauCeti.FormalVertexAxioms.ModeQuotient.TruncatedModeAction

noncomputable section

open scoped VertexOperator BigOperators

namespace TauCeti.FormalVertexAxioms.ModeQuotient

open TauCeti TauCeti.VertexCoefficientComparison

attribute [local instance] LieRing.ofAssociativeRing

variable {K V M : Type*} [CommRing K] [Algebra ℚ K]
  [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]

/-- The state products of the formal vertex algebra, indexed by their signed modes. -/
@[expose] def stateModes (A : FormalVertexAxioms K V) : RawModeMap K V V :=
  fun n =>
    { toFun a := (A.field a)[[n]]
      map_add' a b := by simp
      map_smul' s a := by simp }

omit [Algebra ℚ K] in
@[simp] theorem stateModes_apply (A : FormalVertexAxioms K V) (a : V) (n : ℤ) :
    stateModes A n a = (A.field a)[[n]] := rfl

theorem stateModes_commutator (A : FormalVertexAxioms K V)
    (c a b : V) (t : ℕ) (n : ℤ) :
    stateModes A t c (stateModes A n a b) =
      stateModes A n a (stateModes A t c b) +
      ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℤ) •
        stateModes A ((t : ℤ) + n - j) (stateModes A j c a) b := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ K)
  let : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
  obtain ⟨N, hN⟩ := (A.field c).exists_forall_ncoeff_add_apply_eq_zero a 0
  let J := max N (t + 1)
  have hJ (i : ℕ) (hi : J ≤ i) : ((A.field c)[[(i : ℤ)]]) a = 0 := by
    simpa using hN i ((le_max_left _ _).trans hi)
  have com := LinearMap.congr_fun
    (A.lie_ncoeff_field_eq_sum c a (t : ℤ) n hJ) b
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.sum_apply,
    LinearMap.smul_apply, Ring.choose_natCast] at com
  have hSum :
      (∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℤ) •
        ((A.field (((A.field c)[[(j : ℤ)]]) a))[[t + n - j]]) b) =
      ∑ j ∈ Finset.range J, (Nat.choose t j : ℤ) •
        ((A.field (((A.field c)[[(j : ℤ)]]) a))[[t + n - j]]) b := by
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro j _ hj
    have ht : t < j := by
      simp only [Finset.mem_range] at hj
      omega
    rw [Nat.choose_eq_zero_of_lt ht, Nat.cast_zero, zero_smul]
  simp only [stateModes_apply]
  rw [hSum]
  exact sub_eq_iff_eq_add.mp com |>.trans (add_comm _ _)

/-- A representation of the canonical mode Lie algebra on the given carrier. -/
abbrev ModeLieAction (A : FormalVertexAxioms K V) (M : Type*)
    [AddCommGroup M] [Module K M] :=
  letI := lieRing A
  letI := lieAlgebra A
  A.ModeQuotient →ₗ⁅K⁆ Module.End K M

/-- Apply the representation to the canonical generators to obtain the signed modes. -/
def lieActionModes (A : FormalVertexAxioms K V) (ρ : ModeLieAction A M) :
    RawModeMap K V M :=
  letI := lieRing A
  letI := lieAlgebra A
  fun n => ρ.toLinearMap.comp (generatorₗ A n)

@[simp] theorem lieActionModes_apply (A : FormalVertexAxioms K V) (ρ : ModeLieAction A M)
    (a : V) (n : ℤ) :
    letI := lieRing A
    letI := lieAlgebra A
    lieActionModes A ρ n a = ρ (generator A a n) := by
  change ρ (generatorₗ A n a) = ρ (generator A a n)
  rw [generatorₗ_apply]

theorem lieActionModes_commutator
    (A : FormalVertexAxioms K V) (ρ : ModeLieAction A M)
    (c u : V) (k n : ℤ) (x : M) :
    lieActionModes A ρ k c (lieActionModes A ρ n u x) -
        lieActionModes A ρ n u (lieActionModes A ρ k c x) =
      ∑ᶠ j : ℕ, Ring.choose k j •
        lieActionModes A ρ (n + k - j) (stateModes A j c u) x := by
  let := lieRing A
  let := lieAlgebra A
  obtain ⟨N, hN⟩ := (A.field c).exists_forall_ncoeff_add_apply_eq_zero u 0
  have hCut (i : ℕ) (hi : N ≤ i) : ((A.field c)[[(i : ℤ)]]) u = 0 := by
    simpa using hN i hi
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := N) (fun i hi => by simp [hCut i hi])]
  have h := ρ.map_lie (generator A c k) (generator A u n)
  rw [lie_eq_bracket, bracket_generator_eq_sum A c u k n hCut] at h
  simp only [map_sum, map_zsmul] at h
  have hx := LinearMap.congr_fun h x
  simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.sum_apply,
    LinearMap.smul_apply, lieActionModes_apply, stateModes_apply, add_comm n k] using hx.symm

/-- Construct the data for the span theorem from a genuinely truncated action
of the native mode Lie algebra. Raw Jacobi is not assumed. -/
@[expose] def ofLieAction (A : FormalVertexAxioms K V) (ρ : ModeLieAction A M)
    (tr : ∀ u x n, ∃ N : ℕ, ∀ i ≥ N, lieActionModes A ρ (n + (i : ℤ)) u x = 0) :
    TruncatedModeAction K V M where
  A := lieActionModes A ρ
  Y := stateModes A
  stateTr u v n := (A.field u).exists_forall_ncoeff_add_apply_eq_zero v n
  vectorTr := tr
  outer := lieActionModes_commutator A ρ
  state := stateModes_commutator A

/-- Stability under the state modes implies stability under the full mode Lie
algebra, since its generators linearly span it. -/
theorem lieAction_mem_of_isModeStable (A : FormalVertexAxioms K V) (ρ : ModeLieAction A M)
    (P : Submodule K M)
    (hP : ∀ a n {x}, x ∈ P → lieActionModes A ρ n a x ∈ P)
    {x : M} (hx : x ∈ P) (q : A.ModeQuotient) :
    letI := lieRing A
    letI := lieAlgebra A
    ρ q x ∈ P := by
  let := lieRing A
  let := lieAlgebra A
  let F : A.ModeQuotient →ₗ[K] (M ⧸ P) := P.mkQ.comp (ρ.toLinearMap.flip x)
  have hF : F = 0 := by
    apply TauCeti.FormalVertexAxioms.ModeQuotient.ext A
    intro a n
    change P.mkQ (ρ (generator A a n) x) = 0
    rw [← lieActionModes_apply]
    exact (Submodule.Quotient.mk_eq_zero P).2 (hP a n hx)
  have h := LinearMap.congr_fun hF q
  exact (Submodule.Quotient.mk_eq_zero P).1 h

private def modeExponentCoefficients {X : Type*} [AddCommGroup X] [Module K X]
    (Q : RawModeMap K V X) : StateCoefficients K V X where
  toFun a := fun j => Q (-j - 1) a
  map_add' a b := by ext j x; simp
  map_smul' s a := by ext j x; simp

omit [Algebra ℚ K] in
private theorem modeExponentCoefficients_regular {X : Type*} [AddCommGroup X] [Module K X]
    (Q : RawModeMap K V X)
    (h : ∀ a x, ∃ N : ℕ, ∀ i ≥ N, Q (0 + (i : ℤ)) a x = 0) :
    IsRegular (modeExponentCoefficients Q) := by
  rw [VertexCoefficientComparison.isRegular_iff]
  intro a x
  obtain ⟨N, hN⟩ := h a x
  refine ⟨N, fun n hn => ?_⟩
  have eq : -(-n - 1) - 1 = n := by omega
  change Q (-(-n - 1) - 1) a x = 0
  rw [eq]
  have out := hN n.toNat (by omega)
  simpa [Int.toNat_of_nonneg (by omega : 0 ≤ n)] using out

private def nativeModeFields {X : Type*} [AddCommGroup X] [Module K X]
    (Q : RawModeMap K V X) (h : ∀ a x, ∃ N : ℕ, ∀ i ≥ N, Q (0 + (i : ℤ)) a x = 0) :
    V →ₗ[K] VertexOperator K X :=
  toNativeFields (modeExponentCoefficients Q) (modeExponentCoefficients_regular Q h)

omit [Algebra ℚ K] in
@[simp] private theorem nativeModeFields_ncoeff {X : Type*} [AddCommGroup X] [Module K X]
    (Q : RawModeMap K V X) (h : ∀ a x, ∃ N : ℕ, ∀ i ≥ N, Q (0 + (i : ℤ)) a x = 0)
    (a : V) (n : ℤ) :
    (nativeModeFields Q h a)[[n]] = Q n a := by
  have eq : -(-n - 1) - 1 = n := by omega
  change (toNativeFields _ _ a)[[n]] = _
  rw [ncoeff_toNativeFields]
  change Q (-(-n - 1) - 1) a = Q n a
  rw [eq]

/-- The actual stable quotient is a native weak module. -/
def nativeDefectQuotient (A : FormalVertexAxioms K V) (ρ : ModeLieAction A M)
    (tr : ∀ u x n, ∃ N : ℕ, ∀ i ≥ N, lieActionModes A ρ (n + (i : ℤ)) u x = 0)
    (vac : ∀ n x, lieActionModes A ρ n A.vacuum x = if n = -1 then x else 0) :
    let D := ofLieAction A ρ tr
    A.WeakModule (M ⧸ D.defectSpan) := by
  let D := ofLieAction A ρ tr
  let P := D.defectSpan
  let hp : D.IsModeStable P := D.stableSpan_isModeStable _
  let Q := D.quotientModes P hp
  let hQ a q := D.quotientModes_truncated P hp a q 0
  refine { field := nativeModeFields Q hQ, field_vacuum := ?_, jacobi := ?_ }
  · apply VertexOperator.ext_ncoeff
    intro n
    apply LinearMap.ext
    intro q
    rw [nativeModeFields_ncoeff, VertexOperator.ncoeff_idField]
    have hVac := D.quotientModes_vacuum P hp A.vacuum vac n q
    change Q n A.vacuum q = _
    rw [hVac]
    split <;> simp_all
  · intro a b x m p r
    simp only [nativeModeFields_ncoeff]
    exact sub_eq_zero.mp
      (D.quotientModes_jacobi P hp le_rfl a b m p r x)


private theorem nativeDefectQuotient_ncoeff (A : FormalVertexAxioms K V) (ρ : ModeLieAction A M)
    (tr : ∀ u x n, ∃ N : ℕ, ∀ i ≥ N, lieActionModes A ρ (n + (i : ℤ)) u x = 0)
    (vac : ∀ n x, lieActionModes A ρ n A.vacuum x = if n = -1 then x else 0)
    (a : V) (n : ℤ) :
    let D := ofLieAction A ρ tr
    ((nativeDefectQuotient A ρ tr vac).field a)[[n]] =
      D.quotientModes D.defectSpan (D.stableSpan_isModeStable _) n a := by
  dsimp only [nativeDefectQuotient]
  rw [nativeModeFields_ncoeff]

/-- The quotient projection intertwines every signed mode with its original action. -/
theorem nativeDefectQuotient_projection (A : FormalVertexAxioms K V) (ρ : ModeLieAction A M)
    (tr : ∀ u x n, ∃ N : ℕ, ∀ i ≥ N, lieActionModes A ρ (n + (i : ℤ)) u x = 0)
    (vac : ∀ n x, lieActionModes A ρ n A.vacuum x = if n = -1 then x else 0)
    (a : V) (n : ℤ) (x : M) :
    let P := (ofLieAction A ρ tr).defectSpan
    (((nativeDefectQuotient A ρ tr vac).field a)[[n]]) (P.mkQ x) =
      P.mkQ (lieActionModes A ρ n a x) := by
  dsimp only
  rw [nativeDefectQuotient_ncoeff, TruncatedModeAction.quotientModes_mkQ]
  rfl

private def weakActionModes {W : Type*} [AddCommGroup W] [Module K W]
    {A : FormalVertexAxioms K V} (B : A.WeakModule W) : RawModeMap K V W :=
  fun n =>
    { toFun a := (B.field a)[[n]]
      map_add' a b := by simp
      map_smul' s a := by simp }

/-- A mode intertwiner from the raw input to a genuine weak target factors
through the native weak defect quotient by a unique weak morphism. -/
theorem nativeDefectQuotient_lift {W : Type*} [AddCommGroup W] [Module K W]
    (A : FormalVertexAxioms K V) (ρ : ModeLieAction A M)
    (tr : ∀ u x n, ∃ N : ℕ, ∀ i ≥ N, lieActionModes A ρ (n + (i : ℤ)) u x = 0)
    (vac : ∀ n x, lieActionModes A ρ n A.vacuum x = if n = -1 then x else 0)
    (B : A.WeakModule W) (f : M →ₗ[K] W)
    (modes : ∀ a n x, f (lieActionModes A ρ n a x) = ((B.field a)[[n]]) (f x)) :
    let P := (ofLieAction A ρ tr).defectSpan
    ∃! g : (nativeDefectQuotient A ρ tr vac).Hom B, ∀ x, g (P.mkQ x) = f x := by
  let D := ofLieAction A ρ tr
  let P := D.defectSpan
  let Q := nativeDefectQuotient A ρ tr vac
  change ∃! g : Q.Hom B, ∀ x, g (P.mkQ x) = f x
  have hB (a b : V) (m p r : ℤ) (w : W) :
      signedJacobiDefect (rawMode (weakActionModes B)) (stateMode D.Y) a b m p r w = 0 :=
    sub_eq_zero.mpr (B.jacobi a b w m p r)
  obtain ⟨g, hg, hu⟩ := D.quotientModes_lift_existsUnique (weakActionModes B) f modes hB
  have hCompat (a : V) (n : ℤ) (q : M ⧸ P) :
      g (((Q.field a)[[n]]) q) = ((B.field a)[[n]]) (g q) := by
    change g ((((nativeDefectQuotient A ρ tr vac).field a)[[n]]) q) = _
    rw [nativeDefectQuotient_ncoeff]
    exact hg.2 a n q
  let g' : Q.Hom B := ⟨g, hCompat⟩
  refine ⟨g', fun x => LinearMap.congr_fun hg.1 x, ?_⟩
  intro k hk
  apply TauCeti.FormalVertexAxioms.WeakModule.Hom.toLinearMap_injective
  apply hu
  constructor
  · exact LinearMap.ext hk
  · intro a n q
    change k ((D.quotientModes P (D.stableSpan_isModeStable _) n a) q) =
      ((B.field a)[[n]]) (k q)
    rw [← nativeDefectQuotient_ncoeff A ρ tr vac]
    exact k.map_ncoeff_field_apply a n q


end TauCeti.FormalVertexAxioms.ModeQuotient
